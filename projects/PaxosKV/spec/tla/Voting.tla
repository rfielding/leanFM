---------------------------- MODULE Voting ----------------------------
\* The model spec/Voting.lean proves, as TLA+ writes it, for TLC to search
\* (selfhost.logic.search-to-proof). Acceptors 0..N-1, ballots 0..B-1, values
\* 0..V-1; None (-1) is no vote.
EXTENDS Integers, FiniteSets

CONSTANTS N, B, V
Acc == 0..(N - 1)
Bal == 0..(B - 1)
Val == 0..(V - 1)
None == -1

VARIABLES maxBal, votes

Init == /\ maxBal = [a \in Acc |-> 0]
        /\ votes = [a \in Acc |-> [b \in Bal |-> None]]

IsQ(S) == 2 * Cardinality(S) > N

\* a voted v at c, or did not vote there and never will
Good(c, v) == {a \in Acc : votes[a][c] = v \/ (votes[a][c] = None /\ c < maxBal[a])}
SafeAt(b, v) == \A c \in 0..(b - 1) : IsQ(Good(c, v))
OneValue(b, v) == \A a \in Acc : votes[a][b] \in {None, v}

Promise(a, b) == /\ maxBal[a] < b
                 /\ maxBal' = [maxBal EXCEPT ![a] = b]
                 /\ UNCHANGED votes

Vote(a, b, v) == /\ maxBal[a] <= b
                 /\ votes[a][b] = None
                 /\ OneValue(b, v)
                 /\ SafeAt(b, v)
                 /\ votes' = [votes EXCEPT ![a][b] = v]
                 /\ maxBal' = [maxBal EXCEPT ![a] = b]

Next == \E a \in Acc, b \in Bal : Promise(a, b) \/ \E v \in Val : Vote(a, b, v)

ChosenAt(b, v) == IsQ({a \in Acc : votes[a][b] = v})
Agreement == \A b1, b2 \in Bal, v1, v2 \in Val : ChosenAt(b1, v1) /\ ChosenAt(b2, v2) => v1 = v2

Spec == Init /\ [][Next]_<<maxBal, votes>>
=============================================================================
