/-
Exact sanctions of the Criminal Code.

Imprisonment is a positive reduced rational in years or months. Ordering
converts both ends to months (`year` contributes a factor of 12) and
compares the cross products, so a term of six months is below a term of
ten years. A fine is a positive reduced rational in tax-free minimums.
Neither comparison uses floating point.

`part = 0` means the article has no numbered `N\.` line before this record.
A maximum stores only the high end. A minimum stores only the low end.
Life imprisonment has no fraction. A rate stores how many hours, days or
months replace one amount of the tax-free minimum, or the reverse count
written in the same shape.
-/
namespace CriminalSanctions

inductive TermUnit
  | year
  | month
deriving Repr, DecidableEq, BEq, Inhabited

structure Term where
  num : Nat
  den : Nat
  unit : TermUnit
deriving Repr, DecidableEq, BEq, Inhabited

def Term.wf (t : Term) : Bool :=
  decide (0 < t.num) && decide (0 < t.den) && decide (Nat.gcd t.num t.den = 1)

def Term.scale (t : Term) : Nat :=
  match t.unit with
  | TermUnit.year => 12
  | TermUnit.month => 1

def Term.le (a b : Term) : Bool :=
  decide (a.num * a.scale * b.den ≤ b.num * b.scale * a.den)

def Term.eq (a b : Term) : Bool :=
  decide (a.num = b.num) && decide (a.den = b.den) && (a.unit == b.unit)

/-- Both ends are present. A fixed term has `low = high`. -/
structure TermBound where
  code : Nat
  headingOrdinal : Nat
  part : Nat
  index : Nat
  line : Nat
  low : Term
  high : Term
  excluded : Bool
deriving Repr, DecidableEq, BEq

/-- High end only: `на строк до N` and `на строк не більше N`. -/
structure TermCap where
  code : Nat
  headingOrdinal : Nat
  part : Nat
  index : Nat
  line : Nat
  high : Term
  excluded : Bool
deriving Repr, DecidableEq, BEq

/-- Low end only: `на строк понад N`. -/
structure TermFloor where
  code : Nat
  headingOrdinal : Nat
  part : Nat
  index : Nat
  line : Nat
  low : Term
  excluded : Bool
deriving Repr, DecidableEq, BEq

/-- Life imprisonment. There is no fraction. -/
structure Life where
  code : Nat
  headingOrdinal : Nat
  part : Nat
  index : Nat
  line : Nat
  excluded : Bool
deriving Repr, DecidableEq, BEq

structure Frac where
  num : Nat
  den : Nat
deriving Repr, DecidableEq, BEq, Inhabited

def Frac.wf (f : Frac) : Bool :=
  decide (0 < f.num) && decide (0 < f.den) && decide (Nat.gcd f.num f.den = 1)

def Frac.le (a b : Frac) : Bool :=
  decide (a.num * b.den ≤ b.num * a.den)

def Frac.eq (a b : Frac) : Bool :=
  decide (a.num = b.num) && decide (a.den = b.den)

structure FineBound where
  code : Nat
  headingOrdinal : Nat
  part : Nat
  index : Nat
  line : Nat
  low : Frac
  high : Frac
  excluded : Bool
deriving Repr, DecidableEq, BEq

structure FineCap where
  code : Nat
  headingOrdinal : Nat
  part : Nat
  index : Nat
  line : Nat
  high : Frac
  excluded : Bool
deriving Repr, DecidableEq, BEq

structure FineFloor where
  code : Nat
  headingOrdinal : Nat
  part : Nat
  index : Nat
  line : Nat
  low : Frac
  excluded : Bool
deriving Repr, DecidableEq, BEq

inductive RateBasis
  | hour
  | day
  | month
deriving Repr, DecidableEq, BEq, Inhabited

/-- `basisCount` hours, days or months stand against `amount` tax-free minimums. -/
structure Rate where
  code : Nat
  headingOrdinal : Nat
  part : Nat
  index : Nat
  line : Nat
  basis : RateBasis
  basisCount : Nat
  amount : Frac
  excluded : Bool
deriving Repr, DecidableEq, BEq

/-- Equality does not convert a year into twelve months. -/
theorem imprisonment_eq_false_on_different_unit (a b : Term) (h : a.unit ≠ b.unit) :
    Term.eq a b = false := by
  rcases a with ⟨na, da, ua⟩
  rcases b with ⟨nb, db, ub⟩
  have hu : (ua == ub) = false := by
    cases ua <;> cases ub <;> first | contradiction | rfl
  unfold Term.eq
  rw [hu]
  cases decide (na = nb) <;> cases decide (da = db) <;> rfl

/-- For every `n`, `n` years and `n * 12` months compare as the same length. -/
theorem year_le_same_number_of_months (n : Nat) :
    Term.le
        { num := n, den := 1, unit := TermUnit.year }
        { num := n * 12, den := 1, unit := TermUnit.month }
      = true := by
  simp [Term.le, Term.scale, Nat.mul_one]

/-- For every `n`, `n * 12` months and `n` years compare as the same length. -/
theorem months_le_same_number_of_years (n : Nat) :
    Term.le
        { num := n * 12, den := 1, unit := TermUnit.month }
        { num := n, den := 1, unit := TermUnit.year }
      = true := by
  simp [Term.le, Term.scale, Nat.mul_one]

/-- Every imprisonment length is less than or equal to itself. -/
theorem Term.le_refl (a : Term) : Term.le a a = true := by
  unfold Term.le
  exact decide_eq_true (Nat.le_refl (a.num * a.scale * a.den))

theorem Frac.le_refl (a : Frac) : Frac.le a a = true := by
  unfold Frac.le
  exact decide_eq_true (Nat.le_refl (a.num * a.den))

theorem Frac.eq_false_of_num_ne (a b : Frac) (h : a.num ≠ b.num) :
    Frac.eq a b = false := by
  unfold Frac.eq
  rw [decide_eq_false h]
  rfl

end CriminalSanctions
