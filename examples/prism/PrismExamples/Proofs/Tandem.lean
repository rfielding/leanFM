import PrismExamples.Tandem
import LeanFM.ProbabilisticExactCtmc

/-! # tandem: the long-run customers proved exactly, and the reachable states for every capacity

For every capacity `c ≥ 1` (`reachable_iff`, `irreducible`, `stationary_unique`): the states reached from
the initial state (both queues empty, phase 1) are exactly those with both queues within capacity and the
server in phase 1, or in phase 2 with a customer (`Inv`); every reachable state reaches every other, so a
list of reachable states has at most one stationary distribution. The invariant is inductive (each of the
five commands keeps it, `reach_inv`); the converse fills the second queue a customer at a time (arrive,
then route), then the first, then changes phase (`fromInit`); and every state returns to the initial one by
serving the second queue and routing the first, by induction on `2·sc + sm + ph` (`toward`). PRISM checks
one `c` at a time; these hold for all.

For c=5, `R{"customers"}=? [ S ]` is proved exactly (`tandem5_customers`): over the 66 reachable states,
irreducible, the unique stationary distribution gives a long-run expected number of customers whose exact
value is within 1e-12 of the 5.679249959967679 Storm computes exactly (QVBS, `tandem5_matches_qvbs`). The
certificate is the reachable states, the stationary distribution (solved exactly with `solveStationary`), a
ranking towards the initial state and a breadth-first tree from it, checked by the kernel
(`checkSteady`). That the long-run average equals the stationary distribution's for a finite irreducible
CTMC is the textbook ergodic theorem, not proved in Lean (see LeanFM.ProbabilisticExactCtmc). c=7 (120
states) and larger are not here: the certificate's rationals grow with the states, and c=5 already takes
about 1.3 GB. -/

namespace PrismExamples.Proofs.Tandem
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact PrismExamples.Tandem

/-- The reachable states, as the kernel explores them. -/
def t5S : List St := [⟨0, 1, 0⟩, ⟨1, 1, 0⟩, ⟨2, 1, 0⟩, ⟨0, 1, 1⟩, ⟨1, 2, 0⟩, ⟨3, 1, 0⟩, ⟨1, 1, 1⟩, ⟨2, 2, 0⟩, ⟨4, 1, 0⟩, ⟨2, 1, 1⟩, ⟨3, 2, 0⟩, ⟨0, 1, 2⟩, ⟨1, 2, 1⟩, ⟨5, 1, 0⟩, ⟨3, 1, 1⟩, ⟨4, 2, 0⟩, ⟨1, 1, 2⟩, ⟨2, 2, 1⟩, ⟨4, 1, 1⟩, ⟨5, 2, 0⟩, ⟨2, 1, 2⟩, ⟨3, 2, 1⟩, ⟨0, 1, 3⟩, ⟨1, 2, 2⟩, ⟨5, 1, 1⟩, ⟨3, 1, 2⟩, ⟨4, 2, 1⟩, ⟨1, 1, 3⟩, ⟨2, 2, 2⟩, ⟨4, 1, 2⟩, ⟨5, 2, 1⟩, ⟨2, 1, 3⟩, ⟨3, 2, 2⟩, ⟨0, 1, 4⟩, ⟨1, 2, 3⟩, ⟨5, 1, 2⟩, ⟨3, 1, 3⟩, ⟨4, 2, 2⟩, ⟨1, 1, 4⟩, ⟨2, 2, 3⟩, ⟨4, 1, 3⟩, ⟨5, 2, 2⟩, ⟨2, 1, 4⟩, ⟨3, 2, 3⟩, ⟨0, 1, 5⟩, ⟨1, 2, 4⟩, ⟨5, 1, 3⟩, ⟨3, 1, 4⟩, ⟨4, 2, 3⟩, ⟨1, 1, 5⟩, ⟨2, 2, 4⟩, ⟨4, 1, 4⟩, ⟨5, 2, 3⟩, ⟨2, 1, 5⟩, ⟨3, 2, 4⟩, ⟨1, 2, 5⟩, ⟨5, 1, 4⟩, ⟨3, 1, 5⟩, ⟨4, 2, 4⟩, ⟨2, 2, 5⟩, ⟨4, 1, 5⟩, ⟨5, 2, 4⟩, ⟨3, 2, 5⟩, ⟨5, 1, 5⟩, ⟨4, 2, 5⟩, ⟨5, 2, 5⟩]

/-- The stationary distribution, solved exactly. -/
def t5pi : List (St × Rat) := [(⟨0, 1, 0⟩, mkRat 26553912052672091499604771517090863458616553397266024221 2915514390064647008533483983529316230817441799285053612509393093), (⟨1, 1, 0⟩, mkRat 19496856686771402646878560812911917325151952237950019910730 90380946092004057264538003489408803155340695777836661987791185883), (⟨2, 1, 0⟩, mkRat 565135111977350745121495278212258205294924673839614758521900 90380946092004057264538003489408803155340695777836661987791185883), (⟨0, 1, 1⟩, mkRat 132769560263360457498023857585454317293082766986330121105 2915514390064647008533483983529316230817441799285053612509393093), (⟨1, 2, 0⟩, mkRat 451004892185302328403785330516222447624559309290196762507 90380946092004057264538003489408803155340695777836661987791185883), (⟨3, 1, 0⟩, mkRat 18160944502169793660387275351334462589844776382869123187615000 90380946092004057264538003489408803155340695777836661987791185883), (⟨1, 1, 1⟩, mkRat 103116855409078540375393344885866461452250171532148875754760 90380946092004057264538003489408803155340695777836661987791185883), (⟨2, 2, 0⟩, mkRat 13249932948526575891975033477349874425780781173252906460180 90380946092004057264538003489408803155340695777836661987791185883), (⟨4, 1, 0⟩, mkRat 701822092515074626508589781219001513992685456505974003796790000 90380946092004057264538003489408803155340695777836661987791185883), (⟨2, 1, 1⟩, mkRat 3010758832441572084933831226102860542496325944928131072316800 90380946092004057264538003489408803155340695777836661987791185883), (⟨3, 2, 0⟩, mkRat 390386071505333943633506562201646367606997651465945877485300 90380946092004057264538003489408803155340695777836661987791185883), (⟨0, 1, 2⟩, mkRat 15696050253845262739335192479826028996382736497734795184448 90380946092004057264538003489408803155340695777836661987791185883), (⟨1, 2, 1⟩, mkRat 1505684072680592673876891277193627595677478589198581198252 90380946092004057264538003489408803155340695777836661987791185883), (⟨5, 1, 0⟩, mkRat 1374352566004228110264235269014018459293783568568734010721900000 2915514390064647008533483983529316230817441799285053612509393093), (⟨3, 1, 1⟩, mkRat 97059519202047111406522538041278253217671646736582103739273000 90380946092004057264538003489408803155340695777836661987791185883), (⟨4, 2, 0⟩, mkRat 12611659405863264795577708956633289618542909433037007515240000 90380946092004057264538003489408803155340695777836661987791185883), (⟨1, 1, 2⟩, mkRat 388744511454118518277202651898195450663591792261633429069720 90380946092004057264538003489408803155340695777836661987791185883), (⟨2, 2, 1⟩, mkRat 42362851157102118507768993562230286838925266214459263792360 90380946092004057264538003489408803155340695777836661987791185883), (⟨4, 1, 1⟩, mkRat 121587638268453596048235723224123742387436971898984238869170000 2915514390064647008533483983529316230817441799285053612509393093), (⟨5, 2, 0⟩, mkRat 6387847100561132945116737098425880005162391242759533044345270000 90380946092004057264538003489408803155340695777836661987791185883), (⟨2, 1, 2⟩, mkRat 10686730072095751731201909056037929869731219586348029218116000 90380946092004057264538003489408803155340695777836661987791185883), (⟨3, 2, 1⟩, mkRat 1172826503428214127505047157155582520217344358052981634487500 90380946092004057264538003489408803155340695777836661987791185883), (⟨0, 1, 3⟩, mkRat 47020874552645936930145704041719452526945102502342486417920 90380946092004057264538003489408803155340695777836661987791185883), (⟨1, 2, 2⟩, mkRat 4631103701969925361430126057465256299291102253183334000900 90380946092004057264538003489408803155340695777836661987791185883), (⟨5, 1, 1⟩, mkRat 17793354310490162576552697763622278549090218030285507147205500000 90380946092004057264538003489408803155340695777836661987791185883), (⟨3, 1, 2⟩, mkRat 293707309316383149391073085110927017096404163918936213477515000 90380946092004057264538003489408803155340695777836661987791185883), (⟨4, 2, 1⟩, mkRat 32321091748967555332080377389524785364316740799075111756554000 90380946092004057264538003489408803155340695777836661987791185883), (⟨1, 1, 3⟩, mkRat 1072336173005285557631032726411737896788623658887054698592200 90380946092004057264538003489408803155340695777836661987791185883), (⟨2, 2, 2⟩, mkRat 117292170535682202684422440463385699349810540201585755043240 90380946092004057264538003489408803155340695777836661987791185883), (⟨4, 1, 2⟩, mkRat 1648469669043615435942434987496045315250715201048807641698250000 90380946092004057264538003489408803155340695777836661987791185883), (⟨5, 2, 1⟩, mkRat 32278025030474083150674688305098223954294082030098186063790000 2915514390064647008533483983529316230817441799285053612509393093), (⟨2, 1, 3⟩, mkRat 23256826018716486464738729907602561691874055139465585272488800 90380946092004057264538003489408803155340695777836661987791185883), (⟨3, 2, 2⟩, mkRat 2558582056395525665917834651636222286334529659442979118243300 90380946092004057264538003489408803155340695777836661987791185883), (⟨0, 1, 4⟩, mkRat 104874665310537325675417967867396134213408757369728208425696 90380946092004057264538003489408803155340695777836661987791185883), (⟨1, 2, 3⟩, mkRat 10664948490098588935435686778614393412212575032609999552364 90380946092004057264538003489408803155340695777836661987791185883), (⟨5, 1, 2⟩, mkRat 7843947534124936477352509545694237753582596401085703696086900000 90380946092004057264538003489408803155340695777836661987791185883), (⟨3, 1, 3⟩, mkRat 143355760476600269847036980269547362791066839150977553410069000 90380946092004057264538003489408803155340695777836661987791185883), (⟨4, 2, 2⟩, mkRat 15762124535044965146231846248741391566444786960297747997950000 90380946092004057264538003489408803155340695777836661987791185883), (⟨1, 1, 4⟩, mkRat 1867406134060197059567913906018937775437374186296737083085880 90380946092004057264538003489408803155340695777836661987791185883), (⟨2, 2, 3⟩, mkRat 204907086367297104081499779922784270790752020726989276870760 90380946092004057264538003489408803155340695777836661987791185883), (⟨4, 1, 3⟩, mkRat 739197474508663138386290330810611645265471602127568503419830000 90380946092004057264538003489408803155340695777836661987791185883), (⟨5, 2, 2⟩, mkRat 449654989647698961018336231058329559598580208889914735823190000 90380946092004057264538003489408803155340695777836661987791185883), (⟨2, 1, 4⟩, mkRat 12360108036060554173704775141622692676689101518848245154212800 90380946092004057264538003489408803155340695777836661987791185883), (⟨3, 2, 3⟩, mkRat 1358957048073348345490158777772165509605181889424624819489500 90380946092004057264538003489408803155340695777836661987791185883), (⟨0, 1, 5⟩, mkRat 141364239765796158650825236929787555019465610202889636411504 90380946092004057264538003489408803155340695777836661987791185883), (⟨1, 2, 4⟩, mkRat 15705356535376550198780327740406662339950554767612262160756 90380946092004057264538003489408803155340695777836661987791185883), (⟨5, 1, 3⟩, mkRat 3523572955969327536316589381061130054120318596384517335639100000 90380946092004057264538003489408803155340695777836661987791185883), (⟨3, 1, 4⟩, mkRat 65835899667169892934835054716453962036519944831913858039817000 90380946092004057264538003489408803155340695777836661987791185883), (⟨4, 2, 3⟩, mkRat 7237415743633873323796077983835667987682706892280084310546000 90380946092004057264538003489408803155340695777836661987791185883), (⟨1, 1, 5⟩, mkRat 1045741293232526797641172201403569972537187600957141986874400 90380946092004057264538003489408803155340695777836661987791185883), (⟨2, 2, 4⟩, mkRat 115730018001113908615633640224897708485122502589101038273680 90380946092004057264538003489408803155340695777836661987791185883), (⟨4, 1, 4⟩, mkRat 10754867636878650159932414123537648753508797843251079807350000 2915514390064647008533483983529316230817441799285053612509393093), (⟨5, 2, 3⟩, mkRat 203474485090076791928719638059075493886516558479098178940690000 90380946092004057264538003489408803155340695777836661987791185883), (⟨2, 1, 5⟩, mkRat 5814100825585821227329748380270417510509620378377696642678000 90380946092004057264538003489408803155340695777836661987791185883), (⟨3, 2, 4⟩, mkRat 640897356810265232926684142427786318926580220076237271824500 90380946092004057264538003489408803155340695777836661987791185883), (⟨1, 2, 5⟩, mkRat 8714510776937723313676435011696416437809896674642849890620 90380946092004057264538003489408803155340695777836661987791185883), (⟨5, 1, 4⟩, mkRat 1589372061410675612543432417538636854853119883938933486359500000 90380946092004057264538003489408803155340695777836661987791185883), (⟨3, 1, 5⟩, mkRat 29875236255586184272175292092144215490630559409652982793550000 90380946092004057264538003489408803155340695777836661987791185883), (⟨4, 2, 4⟩, mkRat 3288543367820277957909196465540432108638105246318998750110000 90380946092004057264538003489408803155340695777836661987791185883), (⟨2, 2, 5⟩, mkRat 55712932527329946322478265678667159619088417048683180264500 90380946092004057264538003489408803155340695777836661987791185883), (⟨4, 1, 5⟩, mkRat 150581257763962755245381131803520142352021393642941400474000000 90380946092004057264538003489408803155340695777836661987791185883), (⟨5, 2, 4⟩, mkRat 92846001118479444458269598116378398185345373438020980076350000 90380946092004057264538003489408803155340695777836661987791185883), (⟨3, 2, 5⟩, mkRat 295387745902659824203525988833424428771161675954344173500000 90380946092004057264538003489408803155340695777836661987791185883), (⟨5, 1, 5⟩, mkRat 717053608399822644025624437159619725485816160204482859400000000 90380946092004057264538003489408803155340695777836661987791185883), (⟨4, 2, 5⟩, mkRat 1501000269618572813881114422390521543576146343653131815200000 90380946092004057264538003489408803155340695777836661987791185883), (⟨5, 2, 5⟩, mkRat 43357681768083996270686793969933593992171539728489802046000000 90380946092004057264538003489408803155340695777836661987791185883)]

/-- Each state's distance (in jumps of positive rate) to the initial state. -/
def t5rank : List (St × Nat) := [(⟨0, 1, 0⟩, 0), (⟨1, 1, 0⟩, 2), (⟨2, 1, 0⟩, 4), (⟨0, 1, 1⟩, 1), (⟨1, 2, 0⟩, 2), (⟨3, 1, 0⟩, 6), (⟨1, 1, 1⟩, 3), (⟨2, 2, 0⟩, 4), (⟨4, 1, 0⟩, 8), (⟨2, 1, 1⟩, 5), (⟨3, 2, 0⟩, 6), (⟨0, 1, 2⟩, 2), (⟨1, 2, 1⟩, 3), (⟨5, 1, 0⟩, 10), (⟨3, 1, 1⟩, 7), (⟨4, 2, 0⟩, 8), (⟨1, 1, 2⟩, 4), (⟨2, 2, 1⟩, 5), (⟨4, 1, 1⟩, 9), (⟨5, 2, 0⟩, 10), (⟨2, 1, 2⟩, 6), (⟨3, 2, 1⟩, 7), (⟨0, 1, 3⟩, 3), (⟨1, 2, 2⟩, 4), (⟨5, 1, 1⟩, 11), (⟨3, 1, 2⟩, 8), (⟨4, 2, 1⟩, 9), (⟨1, 1, 3⟩, 5), (⟨2, 2, 2⟩, 6), (⟨4, 1, 2⟩, 10), (⟨5, 2, 1⟩, 11), (⟨2, 1, 3⟩, 7), (⟨3, 2, 2⟩, 8), (⟨0, 1, 4⟩, 4), (⟨1, 2, 3⟩, 5), (⟨5, 1, 2⟩, 12), (⟨3, 1, 3⟩, 9), (⟨4, 2, 2⟩, 10), (⟨1, 1, 4⟩, 6), (⟨2, 2, 3⟩, 7), (⟨4, 1, 3⟩, 11), (⟨5, 2, 2⟩, 12), (⟨2, 1, 4⟩, 8), (⟨3, 2, 3⟩, 9), (⟨0, 1, 5⟩, 5), (⟨1, 2, 4⟩, 6), (⟨5, 1, 3⟩, 13), (⟨3, 1, 4⟩, 10), (⟨4, 2, 3⟩, 11), (⟨1, 1, 5⟩, 7), (⟨2, 2, 4⟩, 8), (⟨4, 1, 4⟩, 12), (⟨5, 2, 3⟩, 13), (⟨2, 1, 5⟩, 9), (⟨3, 2, 4⟩, 10), (⟨1, 2, 5⟩, 7), (⟨5, 1, 4⟩, 14), (⟨3, 1, 5⟩, 11), (⟨4, 2, 4⟩, 12), (⟨2, 2, 5⟩, 9), (⟨4, 1, 5⟩, 13), (⟨5, 2, 4⟩, 14), (⟨3, 2, 5⟩, 11), (⟨5, 1, 5⟩, 15), (⟨4, 2, 5⟩, 13), (⟨5, 2, 5⟩, 15)]

/-- A breadth-first tree from the initial state: each state's parent and depth. -/
def t5tree : List (St × (St × Nat)) := [(⟨0, 1, 0⟩, (⟨0, 1, 0⟩, 0)), (⟨1, 1, 0⟩, (⟨0, 1, 0⟩, 1)), (⟨2, 1, 0⟩, (⟨1, 1, 0⟩, 2)), (⟨0, 1, 1⟩, (⟨1, 1, 0⟩, 2)), (⟨1, 2, 0⟩, (⟨1, 1, 0⟩, 2)), (⟨3, 1, 0⟩, (⟨2, 1, 0⟩, 3)), (⟨1, 1, 1⟩, (⟨2, 1, 0⟩, 3)), (⟨2, 2, 0⟩, (⟨2, 1, 0⟩, 3)), (⟨4, 1, 0⟩, (⟨3, 1, 0⟩, 4)), (⟨2, 1, 1⟩, (⟨3, 1, 0⟩, 4)), (⟨3, 2, 0⟩, (⟨3, 1, 0⟩, 4)), (⟨0, 1, 2⟩, (⟨1, 1, 1⟩, 4)), (⟨1, 2, 1⟩, (⟨1, 1, 1⟩, 4)), (⟨5, 1, 0⟩, (⟨4, 1, 0⟩, 5)), (⟨3, 1, 1⟩, (⟨4, 1, 0⟩, 5)), (⟨4, 2, 0⟩, (⟨4, 1, 0⟩, 5)), (⟨1, 1, 2⟩, (⟨2, 1, 1⟩, 5)), (⟨2, 2, 1⟩, (⟨2, 1, 1⟩, 5)), (⟨4, 1, 1⟩, (⟨5, 1, 0⟩, 6)), (⟨5, 2, 0⟩, (⟨5, 1, 0⟩, 6)), (⟨2, 1, 2⟩, (⟨3, 1, 1⟩, 6)), (⟨3, 2, 1⟩, (⟨3, 1, 1⟩, 6)), (⟨0, 1, 3⟩, (⟨1, 1, 2⟩, 6)), (⟨1, 2, 2⟩, (⟨1, 1, 2⟩, 6)), (⟨5, 1, 1⟩, (⟨4, 1, 1⟩, 7)), (⟨3, 1, 2⟩, (⟨4, 1, 1⟩, 7)), (⟨4, 2, 1⟩, (⟨4, 1, 1⟩, 7)), (⟨1, 1, 3⟩, (⟨2, 1, 2⟩, 7)), (⟨2, 2, 2⟩, (⟨2, 1, 2⟩, 7)), (⟨4, 1, 2⟩, (⟨5, 1, 1⟩, 8)), (⟨5, 2, 1⟩, (⟨5, 1, 1⟩, 8)), (⟨2, 1, 3⟩, (⟨3, 1, 2⟩, 8)), (⟨3, 2, 2⟩, (⟨3, 1, 2⟩, 8)), (⟨0, 1, 4⟩, (⟨1, 1, 3⟩, 8)), (⟨1, 2, 3⟩, (⟨1, 1, 3⟩, 8)), (⟨5, 1, 2⟩, (⟨4, 1, 2⟩, 9)), (⟨3, 1, 3⟩, (⟨4, 1, 2⟩, 9)), (⟨4, 2, 2⟩, (⟨4, 1, 2⟩, 9)), (⟨1, 1, 4⟩, (⟨2, 1, 3⟩, 9)), (⟨2, 2, 3⟩, (⟨2, 1, 3⟩, 9)), (⟨4, 1, 3⟩, (⟨5, 1, 2⟩, 10)), (⟨5, 2, 2⟩, (⟨5, 1, 2⟩, 10)), (⟨2, 1, 4⟩, (⟨3, 1, 3⟩, 10)), (⟨3, 2, 3⟩, (⟨3, 1, 3⟩, 10)), (⟨0, 1, 5⟩, (⟨1, 1, 4⟩, 10)), (⟨1, 2, 4⟩, (⟨1, 1, 4⟩, 10)), (⟨5, 1, 3⟩, (⟨4, 1, 3⟩, 11)), (⟨3, 1, 4⟩, (⟨4, 1, 3⟩, 11)), (⟨4, 2, 3⟩, (⟨4, 1, 3⟩, 11)), (⟨1, 1, 5⟩, (⟨2, 1, 4⟩, 11)), (⟨2, 2, 4⟩, (⟨2, 1, 4⟩, 11)), (⟨4, 1, 4⟩, (⟨5, 1, 3⟩, 12)), (⟨5, 2, 3⟩, (⟨5, 1, 3⟩, 12)), (⟨2, 1, 5⟩, (⟨3, 1, 4⟩, 12)), (⟨3, 2, 4⟩, (⟨3, 1, 4⟩, 12)), (⟨1, 2, 5⟩, (⟨1, 1, 5⟩, 12)), (⟨5, 1, 4⟩, (⟨4, 1, 4⟩, 13)), (⟨3, 1, 5⟩, (⟨4, 1, 4⟩, 13)), (⟨4, 2, 4⟩, (⟨4, 1, 4⟩, 13)), (⟨2, 2, 5⟩, (⟨2, 1, 5⟩, 13)), (⟨4, 1, 5⟩, (⟨5, 1, 4⟩, 14)), (⟨5, 2, 4⟩, (⟨5, 1, 4⟩, 14)), (⟨3, 2, 5⟩, (⟨3, 1, 5⟩, 14)), (⟨5, 1, 5⟩, (⟨4, 1, 5⟩, 15)), (⟨4, 2, 5⟩, (⟨4, 1, 5⟩, 15)), (⟨5, 2, 5⟩, (⟨5, 1, 5⟩, 16))]

/-- The reward structure `customers`: `sc + sm`. -/
def customersR (s : St) : Rat := ((s.sc + s.sm : Nat) : Rat)

/-- The exact long-run expected number of customers for c=5. -/
def customers5 : Rat :=
  mkRat 16557934983059838031215455023655274836602871190669283785615964212 2915514390064647008533483983529316230817441799285053612509393093

#guard_msgs (drop info) in
/-- tandem, c=5: `R{"customers"}=? [ S ]` is `customers5`. -/
theorem tandem5_customers : SteadyReward (chainOf Rat 5) customersR customers5 :=
  steadyReward_of_check (S := t5S) (pi := tget t5pi 0) (s0 := ⟨0, 1, 0⟩) (rank := tget t5rank 0)
    (parent := fun s => (tget t5tree (s, 0) s).1) (depth := fun s => (tget t5tree (s, 0) s).2)
    (by decide +kernel)

#guard_msgs (drop info) in
/-- The exact value is within 1e-12 of the QVBS reference. -/
theorem tandem5_matches_qvbs :
    customers5 - 5.679249959967679 < 1 / 10 ^ 12 ∧ 5.679249959967679 - customers5 < 1 / 10 ^ 12 := by
  decide +kernel

/-- The reachable states: both queues within capacity, the server in phase 1 or 2, and in phase 2 only
with a customer. -/
def Inv (c : Nat) (s : St) : Prop := s.sc ≤ c ∧ s.sm ≤ c ∧ (s.ph = 1 ∨ (s.ph = 2 ∧ 1 ≤ s.sc))

#guard_msgs (drop info) in
theorem mem_jumps {c : Nat} {s : St} {pt : Rat × St} (h : pt ∈ jumps (chainOf Rat c) s) :
    (s.sc < c ∧ pt.2 = { s with sc := s.sc + 1 }) ∨
    (s.sc > 0 ∧ s.ph = 1 ∧ s.sm < c ∧ pt.2 = { s with sc := s.sc - 1, sm := s.sm + 1 }) ∨
    (s.sc > 0 ∧ s.ph = 1 ∧ pt.2 = { s with ph := 2 }) ∨
    (s.sc > 0 ∧ s.ph = 2 ∧ s.sm < c ∧ pt.2 = { s with ph := 1, sc := s.sc - 1, sm := s.sm + 1 }) ∨
    (s.sm > 0 ∧ pt.2 = { s with sm := s.sm - 1 }) := by
  simp only [jumps, chainOf, List.mem_filter, List.mem_flatMap] at h
  obtain ⟨⟨ch, hch, hpt⟩, _⟩ := h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hch
  obtain ⟨hch, _⟩ := hch
  rcases hch with rfl | rfl | rfl | rfl | rfl <;> simp only at hpt <;> split at hpt <;>
    simp_all [List.mem_cons]

#guard_msgs (drop info) in
/-- For every capacity `c`, every state reached from the initial state satisfies `Inv`. -/
theorem reach_inv (c : Nat) {s t : St} (h : Reaches (chainOf Rat c) s t) (hs : Inv c s) : Inv c t := by
  induction h with
  | refl _ => exact hs
  | step pt hpt _ heq _ ih =>
    apply ih
    subst heq
    unfold Inv at hs ⊢
    rcases mem_jumps hpt with ⟨a1, he⟩ | ⟨a1, a2, a3, he⟩ | ⟨a1, a2, he⟩ | ⟨a1, a2, a3, he⟩ | ⟨a1, he⟩ <;>
      rw [he] <;> simp only [true_or, and_true, true_and] <;> omega

#guard_msgs (drop info) in
theorem Reaches.single {C : ChainOf Rat St} {s t : St} {r : Rat} (h : (r, t) ∈ jumps C s) (hr : 0 < r) :
    Reaches C s t := .step (r, t) h hr rfl (.refl t)

#guard_msgs (drop info) in
theorem mem_jumps_of {c : Nat} {s : St} {n : String} {pt : Rat × St}
    (hch : (n, [pt]) ∈ (chainOf Rat c).choices s) (hne : pt.2 ≠ s) : pt ∈ jumps (chainOf Rat c) s :=
  List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(n, [pt]), hch, by simp⟩, by simpa using hne⟩

#guard_msgs (drop info) in
theorem arrive {c : Nat} (hc : 1 ≤ c) {s : St} (h : s.sc < c) :
    Reaches (chainOf Rat c) s { s with sc := s.sc + 1 } := by
  refine Reaches.single (r := 4.0 * Weight.ofNat c) (mem_jumps_of (n := "arrive") ?_ ?_) ?_
  · simp only [chainOf, List.mem_filter]; simp [h]
  · intro he; have := congrArg St.sc he; simp at this
  · have : (0 : Rat) < (c : Rat) := by exact_mod_cast hc
    exact Rat.mul_pos (by decide +kernel) this

#guard_msgs (drop info) in
theorem route1 {c : Nat} {s : St} (h1 : 0 < s.sc) (h2 : s.ph = 1) (h3 : s.sm < c) :
    Reaches (chainOf Rat c) s { s with sc := s.sc - 1, sm := s.sm + 1 } := by
  refine Reaches.single (r := mu1b * 1) (mem_jumps_of (n := "route") ?_ ?_) (by decide +kernel)
  · simp only [chainOf, List.mem_filter]; simp [h1, h2, h3]
  · intro he; have := congrArg St.sm he; simp at this

#guard_msgs (drop info) in
theorem phase {c : Nat} {s : St} (h1 : 0 < s.sc) (h2 : s.ph = 1) :
    Reaches (chainOf Rat c) s { s with ph := 2 } := by
  refine Reaches.single (r := mu1a) (mem_jumps_of (n := "phase") ?_ ?_) (by decide +kernel)
  · simp only [chainOf, List.mem_filter]; simp [h1, h2]
  · intro he; have := congrArg St.ph he; simp at this; omega

#guard_msgs (drop info) in
theorem route2 {c : Nat} {s : St} (h1 : 0 < s.sc) (h2 : s.ph = 2) (h3 : s.sm < c) :
    Reaches (chainOf Rat c) s { s with ph := 1, sc := s.sc - 1, sm := s.sm + 1 } := by
  refine Reaches.single (r := mu2 * 1) (mem_jumps_of (n := "route") ?_ ?_) (by decide +kernel)
  · simp only [chainOf, List.mem_filter]; simp [h1, h2, h3]
  · intro he; have := congrArg St.sm he; simp at this

#guard_msgs (drop info) in
theorem serve {c : Nat} {s : St} (h : 0 < s.sm) :
    Reaches (chainOf Rat c) s { s with sm := s.sm - 1 } := by
  refine Reaches.single (r := kappa) (mem_jumps_of (n := "serveM") ?_ ?_) (by decide +kernel)
  · simp only [chainOf, List.mem_filter]; simp [h]
  · intro he; have := congrArg St.sm he; simp at this; omega

/-- Closes `Inv c s` for a concrete successor `s` from the arithmetic in context. -/
macro "inv_tac" : tactic =>
  `(tactic| (unfold Inv; simp (config := { failIfUnchanged := false }) only [true_or, or_true, and_true, true_and];
             all_goals omega))

/-- The initial state: both queues empty, the server in phase 1. -/
def init : St := ⟨0, 1, 0⟩

#guard_msgs (drop info) in
/-- Every state satisfying `Inv` reaches the initial state: serve the second queue, route the first. -/
theorem toward {c : Nat} (hc : 1 ≤ c) : ∀ m (s : St), 2 * s.sc + s.sm + s.ph = m → Inv c s →
    Reaches (chainOf Rat c) s init := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro s hm hs
    obtain ⟨sc, ph, sm⟩ := s
    unfold Inv at hs; simp only at hs hm
    by_cases hsm : 0 < sm
    · exact (serve (c := c) (s := ⟨sc, ph, sm⟩) hsm).trans
        (ih _ (by simp only; omega) _ rfl (by inv_tac))
    · by_cases hsc : 0 < sc
      · rcases hs.2.2 with hp | ⟨hp, _⟩
        · exact (route1 (c := c) (s := ⟨sc, ph, sm⟩) hsc hp (by simp only; omega)).trans
            (ih _ (by simp only; omega) _ rfl (by inv_tac))
        · exact (route2 (c := c) (s := ⟨sc, ph, sm⟩) hsc hp (by simp only; omega)).trans
            (ih _ (by simp only; omega) _ rfl (by inv_tac))
      · have : sc = 0 ∧ sm = 0 ∧ ph = 1 := by omega
        obtain ⟨rfl, rfl, rfl⟩ := this
        exact .refl _

#guard_msgs (drop info) in
/-- The initial state reaches every state satisfying `Inv`: fill the second queue, then the first, then
change phase. -/
theorem fromInit {c : Nat} (hc : 1 ≤ c) (t : St) (ht : Inv c t) : Reaches (chainOf Rat c) init t := by
  have l1 : ∀ k, k ≤ c → Reaches (chainOf Rat c) init ⟨0, 1, k⟩ := by
    intro k
    induction k with
    | zero => intro _; exact .refl _
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans ((arrive hc (s := ⟨0, 1, k⟩) (by simp only; omega)).trans
        (route1 (s := ⟨1, 1, k⟩) (by simp only; omega) rfl (by simp only; omega)))
  have l2 : ∀ m j, j ≤ c → Reaches (chainOf Rat c) ⟨0, 1, m⟩ ⟨j, 1, m⟩ := by
    intro m j
    induction j with
    | zero => intro _; exact .refl _
    | succ j ih =>
      intro hj
      exact (ih (by omega)).trans (arrive hc (s := ⟨j, 1, m⟩) (by simp only; omega))
  obtain ⟨sc, ph, sm⟩ := t
  unfold Inv at ht; simp only at ht
  have base := (l1 sm (by omega)).trans (l2 sm sc (by omega))
  rcases ht.2.2 with rfl | ⟨rfl, h⟩
  · exact base
  · exact base.trans (phase (s := ⟨sc, 1, sm⟩) (by simp only; omega) rfl)

#guard_msgs (drop info) in
/-- For every capacity `c ≥ 1`, the states reached from the initial state are exactly those satisfying
`Inv`. -/
theorem reachable_iff {c : Nat} (hc : 1 ≤ c) (t : St) :
    Reaches (chainOf Rat c) init t ↔ Inv c t :=
  ⟨fun h => reach_inv c h (by unfold init; inv_tac), fromInit hc t⟩

#guard_msgs (drop info) in
/-- For every capacity `c ≥ 1`, the reachable states are irreducible: each reaches every other. -/
theorem irreducible {c : Nat} (hc : 1 ≤ c) (S : List St) (hS : ∀ s ∈ S, Reaches (chainOf Rat c) init s) :
    Irreducible (chainOf Rat c) S := fun s hs t ht =>
  (toward hc _ s rfl ((reachable_iff hc s).mp (hS s hs))).trans (hS t ht)

#guard_msgs (drop info) in
/-- So for every capacity `c ≥ 1`, a list of reachable states has at most one stationary distribution:
the long-run behaviour does not depend on anything but `c`. -/
theorem stationary_unique {c : Nat} (hc : 1 ≤ c) {S : List St} (hS : ∀ s ∈ S, Reaches (chainOf Rat c) init s)
    {pi pi' : St → Rat} (h1 : Stationary (chainOf Rat c) S pi) (h2 : Stationary (chainOf Rat c) S pi') :
    ∀ s ∈ S, pi s = pi' s :=
  h1.unique h2 (irreducible hc S hS)

/-- info: 'PrismExamples.Proofs.Tandem.tandem5_customers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tandem5_customers
/-- info: 'PrismExamples.Proofs.Tandem.tandem5_matches_qvbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tandem5_matches_qvbs
/-- info: 'PrismExamples.Proofs.Tandem.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reach_inv
/-- info: 'PrismExamples.Proofs.Tandem.reachable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reachable_iff
/-- info: 'PrismExamples.Proofs.Tandem.irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms irreducible
/-- info: 'PrismExamples.Proofs.Tandem.stationary_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stationary_unique

end PrismExamples.Proofs.Tandem
