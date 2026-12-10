import Mathlib

/-- One entry per possible edge, with zero for a yet unrevealed edge. -/
abbrev PekalaFourColours.State := List Nat

def PekalaFourColours.edges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4),
   (2, 3), (2, 4), (3, 4)]

def PekalaFourColours.edgesFor (n : Nat) : List (Nat × Nat) :=
  if n = 5 then PekalaFourColours.edges else
    (List.range n).flatMap fun u =>
      ((List.range n).filter fun v => u < v).map fun v => (u, v)

def PekalaFourColours.colourAt (s : PekalaFourColours.State) (e : Nat) : Nat :=
  s[e]?.getD 0

def PekalaFourColours.incidentFor (n e v : Nat) : Bool :=
  let pair := (PekalaFourColours.edgesFor n)[e]?.getD (0, 0)
  pair.1 == v || pair.2 == v

def PekalaFourColours.degreeFor (n : Nat) (s : PekalaFourColours.State) (v : Nat) : Nat :=
  ((List.range (PekalaFourColours.edgesFor n).length).filter fun e =>
    PekalaFourColours.colourAt s e != 0 && PekalaFourColours.incidentFor n e v).length

def PekalaFourColours.frequencyFor (n : Nat) (s : PekalaFourColours.State) (v c : Nat) : Nat :=
  ((List.range (PekalaFourColours.edgesFor n).length).filter fun e =>
    PekalaFourColours.colourAt s e == c && PekalaFourColours.incidentFor n e v).length

/-- Presenter can stop with a loss for Algorithm exactly in these positions. -/
def PekalaFourColours.terminalBadFor (n : Nat) (s : PekalaFourColours.State) : Bool :=
  ((List.range n).all fun v => 2 <= PekalaFourColours.degreeFor n s v) &&
  ((List.range n).any fun v => PekalaFourColours.degreeFor n s v == 2) &&
  ((List.range n).any fun v =>
    (List.range 4).any fun c =>
      PekalaFourColours.degreeFor n s v < 2 * PekalaFourColours.frequencyFor n s v (c + 1))

/-- Number the used colours by first occurrence in the fixed edge list. -/
def PekalaFourColours.normalizeAux (seen : List Nat) : List Nat → List Nat
  | [] => []
  | c :: cs =>
    if c == 0 then 0 :: PekalaFourColours.normalizeAux seen cs
    else
      let i := seen.idxOf c
      if i < seen.length then (i + 1) :: PekalaFourColours.normalizeAux seen cs
      else (seen.length + 1) :: PekalaFourColours.normalizeAux (seen ++ [c]) cs

def PekalaFourColours.normalize (s : PekalaFourColours.State) : PekalaFourColours.State :=
  PekalaFourColours.normalizeAux [] s

def PekalaFourColours.update (s : PekalaFourColours.State) (e c : Nat) : PekalaFourColours.State :=
  PekalaFourColours.normalize (s.set e c)

def PekalaFourColours.initialFor (n : Nat) : PekalaFourColours.State :=
  List.replicate (PekalaFourColours.edgesFor n).length 0

/-- A reply uses an existing colour or introduces one if fewer than four have been used. -/
def PekalaFourColours.replyCount (s : PekalaFourColours.State) : Nat :=
  min 4 (s.foldl max 0 + 1)

/-- Every legal reveal permits a reply that preserves a winning position. -/
def PekalaFourColours.AlgorithmWinsFor (n : Nat) : Nat → PekalaFourColours.State → Prop
  | 0, s => PekalaFourColours.terminalBadFor n s = false
  | fuel + 1, s =>
      PekalaFourColours.terminalBadFor n s = false ∧
      ∀ e : Nat, e < (PekalaFourColours.edgesFor n).length →
        PekalaFourColours.colourAt s e = 0 →
          ∃ c : Fin (PekalaFourColours.replyCount s),
            PekalaFourColours.AlgorithmWinsFor n fuel (PekalaFourColours.update s e (c.val + 1))

/-- The joint affirmative claim in Pękała’s Problem 11. -/
def wishpool_target_prop : Prop :=
  ∀ n : Nat, n ∈ [5, 6, 7] →
    PekalaFourColours.AlgorithmWinsFor n (PekalaFourColours.edgesFor n).length
      (PekalaFourColours.initialFor n)
