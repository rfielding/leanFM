---------------------------- MODULE Board ----------------------------
(* One move of n-player Go, the same algorithm as spec/Board.lean, in TLA+ for comparison only.  *)
(* LeanFM reads and checks only the Lean; no tool in this repository checks this file.           *)
(* Suicide is legal. Ko, where a game has it, only makes some points illegal to play; it would *)
(* add a condition to Place's guard and change nothing else.                                    *)
EXTENDS Naturals, Sequences, FiniteSets
CONSTANTS N, K                      \* board side, number of players
VARIABLES board, losses, toMove, passed

W         == N + 2                  \* the stored side: the board and its border
Cells     == 0..(W * W - 1)
Players   == 0..(K - 1)
Empty     == K                      \* the colours that are not players
NextStone == K + 1                  \* the temporary stone
Border    == K + 2
Playable(c) == c % W \in 1..N /\ c \div W \in 1..N
Nbrs(i) == <<i - 1, i + 1, i - W, i + W>>       \* west, east, north, south

\* Walk the group of colour col. st holds the stack, the scratch board (visited points), the
\* group found so far and whether an empty point was met. A point is marked as it is pushed.
RECURSIVE Walk(_, _, _, _)
Walk(b, col, st, fuel) ==
  IF st.stack = << >> \/ fuel = 0 THEN st
  ELSE LET i  == Head(st.stack)
           s0 == [st EXCEPT !.stack = Tail(@), !.group = @ \cup {i}]
           Look(s, j) ==
             IF b[j] = Empty THEN [s EXCEPT !.liberty = TRUE]
             ELSE IF b[j] = col /\ ~s.scratch[j]
                  THEN [s EXCEPT !.stack = <<j>> \o @, !.scratch[j] = TRUE]
                  ELSE s
           n  == Nbrs(i)
       IN Walk(b, col, Look(Look(Look(Look(s0, n[1]), n[2]), n[3]), n[4]), fuel - 1)

Group(b, p) ==
  Walk(b, b[p], [stack |-> <<p>>, scratch |-> [c \in Cells |-> c = p],
                 group |-> {}, liberty |-> FALSE], N * N)    \* one visit per playable point

\* Step 3a at one neighbour j: mark its group dead if it is another player's and has no liberty.
\* Every neighbour is judged on the same board b; nothing is removed here.
Dead(b, j) ==
  IF b[j] \in Players /\ b[j] # toMove
  THEN LET g == Group(b, j) IN IF g.liberty THEN {} ELSE g.group
  ELSE {}

Place(m) ==
  LET me   == toMove
      n    == Nbrs(m)
      b1   == [board EXCEPT ![m] = NextStone]                \* 2. the temporary stone
      dead == Dead(b1, n[1]) \cup Dead(b1, n[2])                  \* 3a. mark every dead group
              \cup Dead(b1, n[3]) \cup Dead(b1, n[4])
      b2   == [c \in Cells |-> IF c \in dead THEN Empty ELSE b1[c]]  \* 3b. then remove them
      l2   == [q \in Players |-> losses[q] + Cardinality({c \in dead : b1[c] = q})]
      b3   == [b2 EXCEPT ![m] = me]                              \* 4. our colour replaces it
      own  == Group(b3, m)                                       \* 5. our joined group
      dies == dead = {} /\ ~own.liberty                          \*    suicide, if nothing died
  IN /\ Playable(m) /\ board[m] = Empty
     /\ board'  = IF dies THEN [c \in Cells |-> IF c \in own.group THEN Empty ELSE b3[c]]
                  ELSE b3
     /\ losses' = IF dies THEN [l2 EXCEPT ![me] = @ + Cardinality(own.group)]
                  ELSE l2
     /\ toMove' = (me + 1) % K
     /\ passed' = {}

Pass == /\ UNCHANGED <<board, losses>>
        /\ toMove' = (toMove + 1) % K
        /\ passed' = passed \cup {toMove}

Init == /\ board  = [c \in Cells |-> IF Playable(c) THEN Empty ELSE Border]
        /\ losses = [q \in Players |-> 0]
        /\ toMove = 0
        /\ passed = {}

Next == Pass \/ \E m \in Cells : Place(m)

\* Every stone's group touches an empty point.
Inv == \A c \in Cells : board[c] \in Players => Group(board, c).liberty
=======================================================================
