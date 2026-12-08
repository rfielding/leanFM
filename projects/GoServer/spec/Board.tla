---------------------------- MODULE Board ----------------------------
(* One move of n-player Go, the same algorithm as spec/Board.lean, in TLA+ for comparison only.  *)
(* LeanFM reads only the Lean. make tlc runs TLC on this file and compares its counts with       *)
(* Lean's explore2: evidence that the two compute the same moves, not a proof.                   *)
(* Suicide is legal. Ko, where a game has it, only makes some points illegal to play; it would *)
(* add a condition to Place's guard and change nothing else.                                    *)
EXTENDS Naturals, FiniteSets
CONSTANTS N, K                      \* board side, number of players
VARIABLES board, losses, toMove, passed

Rows      == 0..(N + 1)             \* the board and its border, both ways
Points    == Rows \X Rows           \* <<x, y>>: column x, row y
Players   == 0..(K - 1)
Empty     == K                      \* the colours that are not players
NextStone == K + 1                  \* the temporary stone
Border    == K + 2
Playable(p) == p[1] \in 1..N /\ p[2] \in 1..N
West(p)  == <<p[1] - 1, p[2]>>
East(p)  == <<p[1] + 1, p[2]>>
North(p) == <<p[1], p[2] - 1>>
South(p) == <<p[1], p[2] + 1>>

\* Visit point p in the search for a group of colour col. st holds the scratch board (the points
\* already considered), the stones of the group and whether an empty point was met.
RECURSIVE Visit(_, _, _, _, _)
Visit(b, col, p, st, fuel) ==
  IF fuel = 0 THEN st
  ELSE IF b[p] = Empty THEN [st EXCEPT !.liberty = TRUE]
  ELSE IF b[p] # col \/ st.scratch[p] THEN st
  ELSE LET s0 == [st EXCEPT !.scratch[p] = TRUE, !.group = @ \cup {p}]
           s1 == Visit(b, col, West(p),  s0, fuel - 1)
           s2 == Visit(b, col, East(p),  s1, fuel - 1)
           s3 == Visit(b, col, North(p), s2, fuel - 1)
       IN  Visit(b, col, South(p), s3, fuel - 1)

Fresh == [p \in Points |-> FALSE]   \* a scratch board with nothing considered
Search(b, p) ==
  Visit(b, b[p], p, [scratch |-> Fresh, group |-> {}, liberty |-> FALSE], N * N + 1)

\* Step 2 at one neighbour q: its group is dead if it is another player's and has no liberty.
\* Every neighbour is checked on the same board b; nothing is removed here.
Dead(b, q) ==
  IF b[q] \in Players /\ b[q] # toMove
  THEN LET g == Search(b, q) IN IF g.liberty THEN {} ELSE g.group
  ELSE {}

Place(p) ==
  LET me   == toMove
      \* 1. the temporary stone
      b1   == [board EXCEPT ![p] = NextStone]
      \* 2. mark dead groups beside p, all on b1
      dead == Dead(b1, West(p)) \cup Dead(b1, East(p))
              \cup Dead(b1, North(p)) \cup Dead(b1, South(p))
      \* 3. only then remove the dead
      b2   == [q \in Points |-> IF q \in dead THEN Empty ELSE b1[q]]
      l2   == [c \in Players |-> losses[c] + Cardinality({q \in dead : b1[q] = c})]
      b3   == [b2 EXCEPT ![p] = me]                             \* 4. our colour replaces it
      own  == Search(b3, p)                                     \* 5. our joined group
      dies == dead = {} /\ ~own.liberty                         \*    suicide, if nothing died
  IN /\ Playable(p) /\ board[p] = Empty
     /\ board'  = IF dies THEN [q \in Points |-> IF q \in own.group THEN Empty ELSE b3[q]]
                  ELSE b3
     /\ losses' = IF dies THEN [l2 EXCEPT ![me] = @ + Cardinality(own.group)]
                  ELSE l2
     /\ toMove' = (me + 1) % K
     /\ passed' = {}

Pass == /\ UNCHANGED <<board, losses>>
        /\ toMove' = (toMove + 1) % K
        /\ passed' = passed \cup {toMove}

Init == /\ board  = [p \in Points |-> IF Playable(p) THEN Empty ELSE Border]
        /\ losses = [c \in Players |-> 0]
        /\ toMove = 0
        /\ passed = {}

Next == Pass \/ \E p \in Points : Place(p)

\* TLC's state constraint in spec/Board.cfg: losses grow without end, so a state with a loss
\* over 2 is checked but not expanded.
LossesBounded == \A c \in Players : losses[c] <= 2

\* Every stone's group touches an empty point.
Inv == \A p \in Points : board[p] \in Players => Search(board, p).liberty
=======================================================================
