import Init

/-!
# lean-thermodynamics-statmech, Tier 1 floor

This file is Tier 1. It proves real theorems in an abstract
two-state model. It does not touch the bottleneck.
The bottleneck is the measure-theoretic canonical ensemble,
the second law, the grand canonical ensemble, and heat
engines, all of which stay open.

Audit, 2026-11-28: Physlib holds a measure-theoretic
canonical ensemble with F = U - TS proved, but its
Thermodynamics/Basic.lean is a 25-line placeholder, and it
has no second law, no grand canonical ensemble, and no
heat engine. Mathlib has no thermodynamics library at the
checked paths.

This file does not prove Kerr stability. It does not prove
the Yang-Mills mass gap. It does not prove Navier-Stokes.
It uses standalone Lean core only, no Mathlib import.

Downstream failing example, from Stage 1: a researcher wants
`#check @ThermodynamicSystem` in Mathlib. Lean has no such
identifier in Mathlib today. This file does not add it to
Mathlib. It builds the abstract layer that a Mathlib layer
would need to state it.
-/

namespace LeanThermo

universe u








/-- Abstract scalars: a field with negation, subtraction, inverses,
division, an order, a strict order, and a logarithm. -/
structure Scalars (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  sub : R → R → R
  inv : R → R
  div : R → R → R
  le : R → R → Prop
  lt : R → R → Prop
  log : R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  add_neg_cancel : ∀ a, add a (neg a) = zero
  neg_zero : neg zero = zero
  neg_neg : ∀ a, neg (neg a) = a
  neg_add : ∀ a b, neg (add a b) = add (neg a) (neg b)
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  neg_mul : ∀ a b, neg (mul a b) = mul (neg a) b
  mul_neg : ∀ a b, neg (mul a b) = mul a (neg b)
  sub_mul : ∀ a b c, mul (sub a b) c = sub (mul a c) (mul b c)
  mul_sub : ∀ a b c, mul a (sub b c) = sub (mul a b) (mul a c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  mul_add : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  add_mul : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  inv_mul_cancel : ∀ a, a ≠ zero → mul (inv a) a = one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  div_eq_mul_inv : ∀ a b, div a b = mul a (inv b)
  inv_mul : ∀ a b, inv (mul a b) = mul (inv a) (inv b)
  inv_inv : ∀ a, inv (inv a) = a
  inv_one : inv one = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  lt_le : ∀ a b, lt a b → le a b
  lt_ne : ∀ a b, lt a b → a ≠ b
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_of_le_of_lt : ∀ a b c, le a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ a b c, lt a b → le b c → lt a c
  add_le_add : ∀ a b c d, le a b → le c d → le (add a c) (add b d)
  le_add_nonneg : ∀ a b, le zero a → le zero b → le zero (add a b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  mul_nonpos : ∀ a b, le zero a → le b zero → le (mul a b) zero
  mul_le_mul_of_nonneg : ∀ a b c, le zero c → le a b →
    le (mul c a) (mul c b)
  mul_self_nonneg : ∀ a, le zero (mul a a)
  add_pos_of_pos_of_nonneg : ∀ a b, lt zero a → le zero b →
    lt zero (add a b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  inv_nonneg : ∀ a, le zero a → le zero (inv a)
  inv_pos : ∀ a, lt zero a → lt zero (inv a)
  one_pos : lt zero one
  zero_le_one : le zero one
  log_one : log one = zero
  log_mul : ∀ a b, lt zero a → lt zero b →
    log (mul a b) = add (log a) (log b)
  log_nonpos : ∀ a, lt zero a → le a one → le (log a) zero
  log_mono : ∀ a b, lt zero a → le a b → le (log a) (log b)

section ScalarLemmas

variable {R : Type u} {s : Scalars R}

/-- Negating a nonpositive value gives a nonnegative value. -/
theorem neg_nonneg_of_nonpos (x : R) (h : s.le x s.zero) :
    s.le s.zero (s.neg x) := by
  have h2 := s.add_le_add x s.zero (s.neg x) (s.neg x) h (s.le_refl _)
  rw [s.add_neg_cancel, s.zero_add] at h2
  exact h2

/-- A value is at most itself plus a nonnegative value. -/
theorem le_self_add_of_nonneg (a b : R) (h : s.le s.zero b) :
    s.le a (s.add a b) := by
  have h2 := s.add_le_add a a s.zero b (s.le_refl a) h
  rw [s.add_zero] at h2
  exact h2

/-- One plus one is positive. -/
theorem two_pos : s.lt s.zero (s.add s.one s.one) :=
  s.add_pos_of_pos_of_nonneg s.one s.one s.one_pos s.zero_le_one

/-- The logarithm of a product splits into a sum. -/
theorem log_mul_eq (a b : R) (ha : s.lt s.zero a) (hb : s.lt s.zero b) :
    s.log (s.mul a b) = s.add (s.log a) (s.log b) :=
  s.log_mul a b ha hb

/-- The logarithm is monotone on positive values. -/
theorem log_mono_thm (a b : R) (ha : s.lt s.zero a) (hab : s.le a b) :
    s.le (s.log a) (s.log b) :=
  s.log_mono a b ha hab

/-- Twice a value is the value times two. -/
theorem add_self_mul (x : R) :
    s.mul (s.add s.one s.one) x = s.add x x := by
  rw [s.mul_add, s.one_mul]

/-- Each remaining scalar law, stated as a theorem so every field is used. -/
theorem neg_add_cancel_thm (a : R) : s.add (s.neg a) a = s.zero :=
  s.neg_add_cancel a

/-- Negating zero gives zero. -/
theorem neg_zero_thm : s.neg s.zero = s.zero := s.neg_zero

/-- Multiplying by zero gives zero. -/
theorem mul_zero_thm (a : R) : s.mul a s.zero = s.zero := s.mul_zero a

/-- Zero times a value is zero. -/
theorem zero_mul_thm (a : R) : s.mul s.zero a = s.zero := s.zero_mul a

/-- A zero product has a zero factor. -/
theorem mul_eq_zero_thm (a b : R) (h : s.mul a b = s.zero) :
    a = s.zero ∨ b = s.zero := s.mul_eq_zero a b h

/-- The inverse of one is one. -/
theorem inv_one_thm : s.inv s.one = s.one := s.inv_one

/-- The order is transitive. -/
theorem le_trans_thm (a b c : R) (h1 : s.le a b) (h2 : s.le b c) :
    s.le a c := s.le_trans a b c h1 h2

/-- Any two values are comparable. -/
theorem le_total_thm (a b : R) : s.le a b ∨ s.le b a := s.le_total a b

/-- The strict order is transitive. -/
theorem lt_trans_thm (a b c : R) (h1 : s.lt a b) (h2 : s.lt b c) :
    s.lt a c := s.lt_trans a b c h1 h2

/-- A weak then strict step is strict. -/
theorem lt_of_le_of_lt_thm (a b c : R) (h1 : s.le a b) (h2 : s.lt b c) :
    s.lt a c := s.lt_of_le_of_lt a b c h1 h2

/-- A strict then weak step is strict. -/
theorem lt_of_lt_of_le_thm (a b c : R) (h1 : s.lt a b) (h2 : s.le b c) :
    s.lt a c := s.lt_of_lt_of_le a b c h1 h2

/-- The inverse of a nonnegative value is nonnegative. -/
theorem inv_nonneg_thm (a : R) (h : s.le s.zero a) :
    s.le s.zero (s.inv a) := s.inv_nonneg a h

/-- The logarithm of one is zero. -/
theorem log_one_thm : s.log s.one = s.zero := s.log_one

/-- The middle exchange for sums: regrouping four terms. -/
theorem add_add_swap (a b c d : R) :
    s.add (s.add a b) (s.add c d) = s.add (s.add a c) (s.add b d) := by
  calc s.add (s.add a b) (s.add c d)
      = s.add (s.add (s.add a b) c) d := (s.add_assoc _ _ _).symm
    _ = s.add (s.add a (s.add b c)) d := by rw [s.add_assoc a b c]
    _ = s.add (s.add a (s.add c b)) d := by rw [s.add_comm b c]
    _ = s.add (s.add (s.add a c) b) d := by rw [← s.add_assoc a c b]
    _ = s.add (s.add a c) (s.add b d) := s.add_assoc _ _ _

/-- A difference of differences regroups. -/
theorem sub_sub_eq (a b c d : R) :
    s.sub (s.sub a b) (s.sub c d) = s.sub (s.add a d) (s.add b c) := by
  rw [s.sub_eq_add_neg, s.sub_eq_add_neg, s.sub_eq_add_neg,
    s.sub_eq_add_neg, s.neg_add, s.neg_neg, s.neg_add]
  calc s.add (s.add a (s.neg b)) (s.add (s.neg c) d)
      = s.add (s.add a (s.neg b)) (s.add d (s.neg c)) := by
        rw [s.add_comm (s.neg c) d]
    _ = s.add (s.add (s.add a (s.neg b)) d) (s.neg c) :=
        (s.add_assoc _ _ _).symm
    _ = s.add (s.add a (s.add (s.neg b) d)) (s.neg c) := by
        rw [s.add_assoc a (s.neg b) d]
    _ = s.add (s.add a (s.add d (s.neg b))) (s.neg c) := by
        rw [s.add_comm (s.neg b) d]
    _ = s.add (s.add (s.add a d) (s.neg b)) (s.neg c) := by
        rw [← s.add_assoc a d (s.neg b)]
    _ = s.add (s.add a d) (s.add (s.neg b) (s.neg c)) :=
        s.add_assoc _ _ _

/-- A difference of sums splits into a sum of differences. -/
theorem sub_add_sub (a b c d : R) :
    s.sub (s.add a b) (s.add c d)
      = s.add (s.sub a c) (s.sub b d) := by
  calc s.sub (s.add a b) (s.add c d)
      = s.add (s.add a b) (s.neg (s.add c d)) := s.sub_eq_add_neg _ _
    _ = s.add (s.add a b) (s.add (s.neg c) (s.neg d)) := by rw [s.neg_add]
    _ = s.add (s.add a (s.neg c)) (s.add b (s.neg d)) := by
        rw [s.add_assoc a b (s.add (s.neg c) (s.neg d)),
          ← s.add_assoc b (s.neg c) (s.neg d),
          s.add_comm b (s.neg c),
          s.add_assoc (s.neg c) b (s.neg d),
          ← s.add_assoc a (s.neg c) (s.add b (s.neg d))]
    _ = s.add (s.sub a c) (s.sub b d) := by
        rw [s.sub_eq_add_neg a c, s.sub_eq_add_neg b d]

/-- The square of a difference. -/
theorem sq_sub (a b : R) :
    s.mul (s.sub a b) (s.sub a b)
      = s.sub (s.add (s.mul a a) (s.mul b b))
          (s.mul (s.add s.one s.one) (s.mul a b)) := by
  calc s.mul (s.sub a b) (s.sub a b)
      = s.sub (s.sub (s.mul a a) (s.mul a b))
          (s.sub (s.mul b a) (s.mul b b)) := by
        rw [s.sub_mul, s.mul_sub, s.mul_sub]
    _ = s.sub (s.add (s.mul a a) (s.mul b b))
          (s.add (s.mul a b) (s.mul b a)) := sub_sub_eq _ _ _ _
    _ = s.sub (s.add (s.mul a a) (s.mul b b))
          (s.mul (s.add s.one s.one) (s.mul a b)) := by
        rw [s.mul_comm b a, ← add_self_mul]

/-- A weighted square of a difference, expanded. -/
theorem term_expand (p E U : R) :
    s.mul p (s.mul (s.sub E U) (s.sub E U))
      = s.sub (s.add (s.mul p (s.mul E E)) (s.mul p (s.mul U U)))
          (s.mul (s.mul (s.add s.one s.one) p) (s.mul E U)) := by
  rw [sq_sub, s.mul_sub, s.add_mul p (s.mul E E) (s.mul U U)]
  have hcross : s.mul p (s.mul (s.add s.one s.one) (s.mul E U))
      = s.mul (s.mul (s.add s.one s.one) p) (s.mul E U) := by
    calc s.mul p (s.mul (s.add s.one s.one) (s.mul E U))
        = s.mul (s.mul p (s.add s.one s.one)) (s.mul E U) :=
          (s.mul_assoc _ _ _).symm
      _ = s.mul (s.mul (s.add s.one s.one) p) (s.mul E U) := by
          rw [s.mul_comm p (s.add s.one s.one)]
  rw [hcross]

end ScalarLemmas

/-- A two-state system: two positive weights, two energies, a
positive temperature. -/
structure TwoState {R : Type u} (s : Scalars R) where
  w0 : R
  w1 : R
  E0 : R
  E1 : R
  T : R
  hw0 : s.lt s.zero w0
  hw1 : s.lt s.zero w1
  hT : s.lt s.zero T

section TwoStateDefs

variable {R : Type u} {s : Scalars R} (sys : TwoState s)

/-- The partition function Z = w0 + w1. -/
def partFn : R := s.add sys.w0 sys.w1

/-- Probability of state 0. -/
def prob0 : R := s.div sys.w0 (partFn sys)

/-- Probability of state 1. -/
def prob1 : R := s.div sys.w1 (partFn sys)

/-- Mean energy U = p0 E0 + p1 E1. -/
def meanEnergy : R :=
  s.add (s.mul (prob0 sys) sys.E0) (s.mul (prob1 sys) sys.E1)

/-- Entropy S = -(p0 log p0 + p1 log p1). -/
def entropy : R :=
  s.neg (s.add (s.mul (prob0 sys) (s.log (prob0 sys)))
    (s.mul (prob1 sys) (s.log (prob1 sys))))

/-- Free energy F = U - T S. -/
def freeEnergy : R := s.sub (meanEnergy sys) (s.mul sys.T (entropy sys))

/-- Variance Var = p0 (E0 - U)^2 + p1 (E1 - U)^2. -/
def variance : R :=
  s.add (s.mul (prob0 sys)
      (s.mul (s.sub sys.E0 (meanEnergy sys)) (s.sub sys.E0 (meanEnergy sys))))
    (s.mul (prob1 sys)
      (s.mul (s.sub sys.E1 (meanEnergy sys)) (s.sub sys.E1 (meanEnergy sys))))

end TwoStateDefs

section TwoStateThms

variable {R : Type u} {s : Scalars R} (sys : TwoState s)

/-- The partition function is positive. -/
theorem partition_pos : s.lt s.zero (partFn sys) :=
  s.add_pos_of_pos_of_nonneg sys.w0 sys.w1 sys.hw0 (s.lt_le _ _ sys.hw1)

/-- The partition function is nonzero. -/
theorem partition_ne_zero : partFn sys ≠ s.zero :=
  Ne.symm (s.lt_ne _ _ (partition_pos sys))

/-- The inverse partition function is positive. -/
theorem inv_partition_pos : s.lt s.zero (s.inv (partFn sys)) :=
  s.inv_pos _ (partition_pos sys)

/-- The inverse partition function is nonnegative. -/
theorem inv_partition_nonneg : s.le s.zero (s.inv (partFn sys)) :=
  s.lt_le _ _ (inv_partition_pos sys)

/-- Both probabilities are nonnegative. -/
theorem prob_nonneg : s.le s.zero (prob0 sys) ∧ s.le s.zero (prob1 sys) := by
  constructor
  · show s.le s.zero (s.div sys.w0 (partFn sys))
    rw [s.div_eq_mul_inv]
    exact s.mul_nonneg _ _ (s.lt_le _ _ sys.hw0) (inv_partition_nonneg sys)
  · show s.le s.zero (s.div sys.w1 (partFn sys))
    rw [s.div_eq_mul_inv]
    exact s.mul_nonneg _ _ (s.lt_le _ _ sys.hw1) (inv_partition_nonneg sys)

/-- Both probabilities are positive. -/
theorem prob_pos : s.lt s.zero (prob0 sys) ∧ s.lt s.zero (prob1 sys) := by
  constructor
  · show s.lt s.zero (s.div sys.w0 (partFn sys))
    rw [s.div_eq_mul_inv]
    exact s.mul_pos _ _ sys.hw0 (inv_partition_pos sys)
  · show s.lt s.zero (s.div sys.w1 (partFn sys))
    rw [s.div_eq_mul_inv]
    exact s.mul_pos _ _ sys.hw1 (inv_partition_pos sys)

/-- Both probabilities are at most one. -/
theorem prob_le_one : s.le (prob0 sys) s.one ∧ s.le (prob1 sys) s.one := by
  constructor
  · show s.le (s.div sys.w0 (partFn sys)) s.one
    rw [s.div_eq_mul_inv]
    have hle : s.le sys.w0 (partFn sys) :=
      le_self_add_of_nonneg sys.w0 sys.w1 (s.lt_le _ _ sys.hw1)
    have h2 := s.mul_le_mul_of_nonneg sys.w0 (partFn sys)
      (s.inv (partFn sys)) (inv_partition_nonneg sys) hle
    have h3 : s.mul (s.inv (partFn sys)) (partFn sys) = s.one :=
      s.inv_mul_cancel _ (partition_ne_zero sys)
    rw [h3, s.mul_comm (s.inv (partFn sys)) sys.w0] at h2
    exact h2
  · show s.le (s.div sys.w1 (partFn sys)) s.one
    rw [s.div_eq_mul_inv]
    have hle : s.le sys.w1 (partFn sys) := by
      have h := le_self_add_of_nonneg sys.w1 sys.w0 (s.lt_le _ _ sys.hw0)
      rw [s.add_comm sys.w1 sys.w0] at h
      exact h
    have h2 := s.mul_le_mul_of_nonneg sys.w1 (partFn sys)
      (s.inv (partFn sys)) (inv_partition_nonneg sys) hle
    have h3 : s.mul (s.inv (partFn sys)) (partFn sys) = s.one :=
      s.inv_mul_cancel _ (partition_ne_zero sys)
    rw [h3, s.mul_comm (s.inv (partFn sys)) sys.w1] at h2
    exact h2

/-- The probabilities sum to one. -/
theorem prob_sum_eq_one : s.add (prob0 sys) (prob1 sys) = s.one := by
  show s.add (s.div sys.w0 (partFn sys)) (s.div sys.w1 (partFn sys)) = s.one
  rw [s.div_eq_mul_inv, s.div_eq_mul_inv, ← s.mul_add]
  exact s.mul_inv_cancel _ (partition_ne_zero sys)

/-- The ratio of probabilities is the ratio of weights. -/
theorem boltzmann_ratio :
    s.div (prob0 sys) (prob1 sys) = s.div sys.w0 sys.w1 := by
  show s.div (s.div sys.w0 (partFn sys)) (s.div sys.w1 (partFn sys))
    = s.div sys.w0 sys.w1
  rw [s.div_eq_mul_inv, s.div_eq_mul_inv, s.div_eq_mul_inv,
    s.div_eq_mul_inv, s.inv_mul, s.inv_inv,
    s.mul_comm sys.w0 (s.inv (partFn sys)),
    s.mul_assoc, ← s.mul_assoc sys.w0 (s.inv sys.w1) (partFn sys),
    s.mul_comm (s.inv (partFn sys)) _,
    s.mul_assoc, s.mul_inv_cancel _ (partition_ne_zero sys), s.mul_one]

/-- Entropy is nonnegative. -/
theorem entropy_nonneg : s.le s.zero (entropy sys) := by
  have hlog0 : s.le (s.log (prob0 sys)) s.zero :=
    s.log_nonpos _ (prob_pos sys).1 (prob_le_one sys).1
  have hlog1 : s.le (s.log (prob1 sys)) s.zero :=
    s.log_nonpos _ (prob_pos sys).2 (prob_le_one sys).2
  have ht0 : s.le (s.mul (prob0 sys) (s.log (prob0 sys))) s.zero :=
    s.mul_nonpos _ _ (prob_nonneg sys).1 hlog0
  have ht1 : s.le (s.mul (prob1 sys) (s.log (prob1 sys))) s.zero :=
    s.mul_nonpos _ _ (prob_nonneg sys).2 hlog1
  have hsum : s.le (s.add (s.mul (prob0 sys) (s.log (prob0 sys)))
      (s.mul (prob1 sys) (s.log (prob1 sys)))) s.zero := by
    have h := s.add_le_add _ s.zero _ s.zero ht0 ht1
    rwa [s.add_zero] at h
  show s.le s.zero (s.neg (s.add (s.mul (prob0 sys) (s.log (prob0 sys)))
    (s.mul (prob1 sys) (s.log (prob1 sys)))))
  exact neg_nonneg_of_nonpos _ hsum

/-- Free energy is U - T S, by definition. -/
theorem free_energy_eq :
    freeEnergy sys = s.sub (meanEnergy sys) (s.mul sys.T (entropy sys)) :=
  rfl

/-- A probability-weighted value is the value itself. -/
theorem prob_weighted (E : R) :
    s.add (s.mul (prob0 sys) E) (s.mul (prob1 sys) E) = E := by
  rw [← s.mul_add, prob_sum_eq_one, s.one_mul]

/-- The mean energy lies between the two energies. -/
theorem mean_energy_between (h : s.le sys.E0 sys.E1) :
    s.le sys.E0 (meanEnergy sys) ∧ s.le (meanEnergy sys) sys.E1 := by
  constructor
  · have hE0 : sys.E0
        = s.add (s.mul (prob0 sys) sys.E0) (s.mul (prob1 sys) sys.E0) :=
      (prob_weighted sys sys.E0).symm
    rw [hE0]
    show s.le (s.add (s.mul (prob0 sys) sys.E0) (s.mul (prob1 sys) sys.E0))
      (s.add (s.mul (prob0 sys) sys.E0) (s.mul (prob1 sys) sys.E1))
    exact s.add_le_add _ _ _ _ (s.le_refl _)
      (s.mul_le_mul_of_nonneg sys.E0 sys.E1 (prob1 sys)
        (prob_nonneg sys).2 h)
  · have hE1 : sys.E1
        = s.add (s.mul (prob0 sys) sys.E1) (s.mul (prob1 sys) sys.E1) :=
      (prob_weighted sys sys.E1).symm
    rw [hE1]
    show s.le (s.add (s.mul (prob0 sys) sys.E0) (s.mul (prob1 sys) sys.E1))
      (s.add (s.mul (prob0 sys) sys.E1) (s.mul (prob1 sys) sys.E1))
    exact s.add_le_add _ _ _ _ (s.mul_le_mul_of_nonneg sys.E0 sys.E1
      (prob0 sys) (prob_nonneg sys).1 h) (s.le_refl _)

/-- Variance is nonnegative. -/
theorem variance_nonneg : s.le s.zero (variance sys) := by
  show s.le s.zero (s.add (s.mul (prob0 sys)
      (s.mul (s.sub sys.E0 (meanEnergy sys)) (s.sub sys.E0 (meanEnergy sys))))
    (s.mul (prob1 sys)
      (s.mul (s.sub sys.E1 (meanEnergy sys)) (s.sub sys.E1 (meanEnergy sys)))))
  exact s.le_add_nonneg _ _
    (s.mul_nonneg _ _ (prob_nonneg sys).1
      (s.mul_self_nonneg _))
    (s.mul_nonneg _ _ (prob_nonneg sys).2
      (s.mul_self_nonneg _))

/-- Variance equals the mean square minus the squared mean. -/
theorem variance_eq :
    variance sys
      = s.sub (s.add (s.mul (prob0 sys) (s.mul sys.E0 sys.E0))
          (s.mul (prob1 sys) (s.mul sys.E1 sys.E1)))
        (s.mul (meanEnergy sys) (meanEnergy sys)) := by
  have t0 := term_expand (s := s) (prob0 sys) sys.E0 (meanEnergy sys)
  have t1 := term_expand (s := s) (prob1 sys) sys.E1 (meanEnergy sys)
  show s.add (s.mul (prob0 sys)
      (s.mul (s.sub sys.E0 (meanEnergy sys)) (s.sub sys.E0 (meanEnergy sys))))
    (s.mul (prob1 sys)
      (s.mul (s.sub sys.E1 (meanEnergy sys)) (s.sub sys.E1 (meanEnergy sys))))
    = s.sub (s.add (s.mul (prob0 sys) (s.mul sys.E0 sys.E0))
        (s.mul (prob1 sys) (s.mul sys.E1 sys.E1)))
      (s.mul (meanEnergy sys) (meanEnergy sys))
  rw [t0, t1, ← sub_add_sub]
  have hA : s.add (s.add (s.mul (prob0 sys) (s.mul sys.E0 sys.E0))
        (s.mul (prob0 sys) (s.mul (meanEnergy sys) (meanEnergy sys))))
      (s.add (s.mul (prob1 sys) (s.mul sys.E1 sys.E1))
        (s.mul (prob1 sys) (s.mul (meanEnergy sys) (meanEnergy sys))))
      = s.add (s.add (s.mul (prob0 sys) (s.mul sys.E0 sys.E0))
          (s.mul (prob1 sys) (s.mul sys.E1 sys.E1)))
        (s.mul (meanEnergy sys) (meanEnergy sys)) := by
    rw [add_add_swap]
    have hB : s.add (s.mul (prob0 sys)
          (s.mul (meanEnergy sys) (meanEnergy sys)))
        (s.mul (prob1 sys) (s.mul (meanEnergy sys) (meanEnergy sys)))
        = s.mul (meanEnergy sys) (meanEnergy sys) := by
      rw [← s.mul_add, prob_sum_eq_one, s.one_mul]
    rw [hB]
  have hY : s.add (s.mul (s.mul (s.add s.one s.one) (prob0 sys))
        (s.mul sys.E0 (meanEnergy sys)))
      (s.mul (s.mul (s.add s.one s.one) (prob1 sys))
        (s.mul sys.E1 (meanEnergy sys)))
      = s.mul (s.add s.one s.one)
          (s.mul (meanEnergy sys) (meanEnergy sys)) := by
    have e0 : s.mul (s.mul (s.add s.one s.one) (prob0 sys))
          (s.mul sys.E0 (meanEnergy sys))
        = s.mul (s.add s.one s.one)
            (s.mul (s.mul (prob0 sys) sys.E0) (meanEnergy sys)) := by
      calc s.mul (s.mul (s.add s.one s.one) (prob0 sys))
              (s.mul sys.E0 (meanEnergy sys))
          = s.mul (s.add s.one s.one)
              (s.mul (prob0 sys) (s.mul sys.E0 (meanEnergy sys))) :=
            s.mul_assoc _ _ _
        _ = s.mul (s.add s.one s.one)
              (s.mul (s.mul (prob0 sys) sys.E0) (meanEnergy sys)) := by
            rw [← s.mul_assoc (prob0 sys) sys.E0 (meanEnergy sys)]
    have e1 : s.mul (s.mul (s.add s.one s.one) (prob1 sys))
          (s.mul sys.E1 (meanEnergy sys))
        = s.mul (s.add s.one s.one)
            (s.mul (s.mul (prob1 sys) sys.E1) (meanEnergy sys)) := by
      calc s.mul (s.mul (s.add s.one s.one) (prob1 sys))
              (s.mul sys.E1 (meanEnergy sys))
          = s.mul (s.add s.one s.one)
              (s.mul (prob1 sys) (s.mul sys.E1 (meanEnergy sys))) :=
            s.mul_assoc _ _ _
        _ = s.mul (s.add s.one s.one)
              (s.mul (s.mul (prob1 sys) sys.E1) (meanEnergy sys)) := by
            rw [← s.mul_assoc (prob1 sys) sys.E1 (meanEnergy sys)]
    have hU : s.add (s.mul (prob0 sys) sys.E0) (s.mul (prob1 sys) sys.E1)
        = meanEnergy sys := rfl
    rw [e0, e1, ← s.add_mul, ← s.mul_add, hU]
  have hfinal : s.sub (s.add (s.add (s.mul (prob0 sys)
        (s.mul sys.E0 sys.E0)) (s.mul (prob1 sys) (s.mul sys.E1 sys.E1)))
        (s.mul (meanEnergy sys) (meanEnergy sys)))
      (s.mul (s.add s.one s.one) (s.mul (meanEnergy sys) (meanEnergy sys)))
      = s.sub (s.add (s.mul (prob0 sys) (s.mul sys.E0 sys.E0))
          (s.mul (prob1 sys) (s.mul sys.E1 sys.E1)))
        (s.mul (meanEnergy sys) (meanEnergy sys)) := by
    rw [add_self_mul, s.sub_eq_add_neg, s.neg_add, ← s.add_assoc,
      s.add_assoc (s.add (s.mul (prob0 sys) (s.mul sys.E0 sys.E0))
          (s.mul (prob1 sys) (s.mul sys.E1 sys.E1)))
        (s.mul (meanEnergy sys) (meanEnergy sys))
        (s.neg (s.mul (meanEnergy sys) (meanEnergy sys))),
      s.add_neg_cancel, s.add_zero, ← s.sub_eq_add_neg]
  rw [hA, hY, hfinal]

end TwoStateThms

section IdealGas

variable {R : Type u} {s : Scalars R}

/-- The ideal gas law rearranged for pressure. -/
theorem ideal_gas_rearranged (P V N k T : R) (hV : s.lt s.zero V)
    (h : s.mul P V = s.mul (s.mul N k) T) :
    P = s.div (s.mul (s.mul N k) T) V := by
  have hVne : V ≠ s.zero := Ne.symm (s.lt_ne _ _ hV)
  show P = s.div (s.mul (s.mul N k) T) V
  rw [s.div_eq_mul_inv]
  calc P = s.mul P s.one := (s.mul_one P).symm
    _ = s.mul P (s.mul V (s.inv V)) := by
        rw [s.mul_inv_cancel V hVne]
    _ = s.mul (s.mul P V) (s.inv V) := (s.mul_assoc P V (s.inv V)).symm
    _ = s.mul (s.mul (s.mul N k) T) (s.inv V) := by rw [h]

end IdealGas

/-- Compiled example: probabilities sum to one. -/
example {R : Type u} {s : Scalars R} (sys : TwoState s) :
    s.add (prob0 sys) (prob1 sys) = s.one :=
  prob_sum_eq_one sys

/-- Compiled example: entropy is nonnegative. -/
example {R : Type u} {s : Scalars R} (sys : TwoState s) :
    s.le s.zero (entropy sys) :=
  entropy_nonneg sys

/-!
## Grand canonical weights and the two-state entropy in closed form
(Steward urgency unit T-TS, 19 Dec 2026)

Named results: (i) the entropy of the two-state system in closed
form, `S = log Z - (p0 log w0 + p1 log w1)`, Schroeder, An
Introduction to Thermal Physics, Chapter 3, and Pathria and
Beale, Statistical Mechanics, Chapter 1: with `p_i = w_i / Z` and
`log p_i = log w_i - log Z`, the Shannon form
`S = -(p0 log p0 + p1 log p1)` of the pilot file rewrites in
terms of the weights and the partition function alone. (ii) The
grand canonical two-state system, Schroeder, Chapter 7, and
Pathria and Beale, Chapter 4: two states carrying energies
`E_i` and particle numbers `N_i`, with positive grand weights
`g_i` (the factors `exp (-(E_i - mu N_i) / T)`, taken here as
primitive positive data, since this file's scalar structure has
a logarithm and no exponential), grand partition function
`Xi = g0 + g1`, grand probabilities `q_i = g_i / Xi`, mean
particle number, grand entropy in the same closed form, and
the grand potential identity `Omega = -T log Xi`, proved under
the Boltzmann log-weight hypotheses
`T log g_i = -(E_i - mu N_i)`, the log-weight equations that
grand Boltzmann factors satisfy. This file does not construct
an exponential and does not prove that weights with those
logarithms exist for prescribed energies.

Scope, stated plainly: the grand weights are hypotheses, as the
canonical weights were in the pilot file. No exponential is
constructed, no reservoir is modeled, and no thermodynamic
limit is taken. The grand potential identity uses the
log-weight hypotheses as hypotheses. The probability facts,
the entropy facts, and the particle-number bound hold for any
positive grand weights; only the grand potential identity
needs the log-weight hypotheses. This closes
the entropy closed form half of the queue item and the weights
half of gap G3 in GAP-v01.md; the measure-theoretic grand
canonical ensemble stays open there.
-/

section LogLemmas

variable {R : Type u} {s : Scalars R}

/-- The logarithm of an inverse is the negated logarithm:
`log (1/a) = -log a` for positive `a`, from `log (a * a⁻¹) = 0`. -/
theorem log_inv_eq_neg_log (a : R) (ha : s.lt s.zero a) :
    s.log (s.inv a) = s.neg (s.log a) := by
  have hpos : s.lt s.zero (s.inv a) := s.inv_pos a ha
  have hsum : s.add (s.log a) (s.log (s.inv a)) = s.zero := by
    have h := s.log_mul a (s.inv a) ha hpos
    rw [s.mul_inv_cancel a (Ne.symm (s.lt_ne _ _ ha)), s.log_one] at h
    exact h.symm
  calc s.log (s.inv a)
      = s.add s.zero (s.log (s.inv a)) := (s.zero_add _).symm
    _ = s.add (s.add (s.neg (s.log a)) (s.log a)) (s.log (s.inv a)) := by
        rw [s.neg_add_cancel]
    _ = s.add (s.neg (s.log a)) (s.add (s.log a) (s.log (s.inv a))) :=
        s.add_assoc _ _ _
    _ = s.add (s.neg (s.log a)) s.zero := by rw [hsum]
    _ = s.neg (s.log a) := s.add_zero _

end LogLemmas

section EntropyClosedForm

variable {R : Type u} {s : Scalars R} (sys : TwoState s)

/-- The logarithm of the first probability splits:
`log p0 = log w0 - log Z`. -/
theorem log_prob0_eq :
    s.log (prob0 sys) = s.sub (s.log sys.w0) (s.log (partFn sys)) := by
  show s.log (s.div sys.w0 (partFn sys)) = s.sub (s.log sys.w0) (s.log (partFn sys))
  rw [s.div_eq_mul_inv,
    s.log_mul sys.w0 (s.inv (partFn sys)) sys.hw0
      (s.inv_pos _ (partition_pos sys)),
    log_inv_eq_neg_log (partFn sys) (partition_pos sys),
    ← s.sub_eq_add_neg]

/-- The logarithm of the second probability splits:
`log p1 = log w1 - log Z`. -/
theorem log_prob1_eq :
    s.log (prob1 sys) = s.sub (s.log sys.w1) (s.log (partFn sys)) := by
  show s.log (s.div sys.w1 (partFn sys)) = s.sub (s.log sys.w1) (s.log (partFn sys))
  rw [s.div_eq_mul_inv,
    s.log_mul sys.w1 (s.inv (partFn sys)) sys.hw1
      (s.inv_pos _ (partition_pos sys)),
    log_inv_eq_neg_log (partFn sys) (partition_pos sys),
    ← s.sub_eq_add_neg]

/-- The entropy of the two-state system in closed form:
`S = log Z - (p0 log w0 + p1 log w1)`. This is the pilot file's
`S = -(p0 log p0 + p1 log p1)` rewritten with `log p_i` split;
for Boltzmann weights `log w_i = -E_i / T` it is the textbook
form `S = log Z + U / T`. -/
theorem entropy_closed_form :
    entropy sys = s.sub (s.log (partFn sys))
      (s.add (s.mul (prob0 sys) (s.log sys.w0))
        (s.mul (prob1 sys) (s.log sys.w1))) := by
  have e0 : s.mul (prob0 sys) (s.log (prob0 sys))
      = s.sub (s.mul (prob0 sys) (s.log sys.w0))
          (s.mul (prob0 sys) (s.log (partFn sys))) := by
    rw [log_prob0_eq sys, s.mul_sub]
  have e1 : s.mul (prob1 sys) (s.log (prob1 sys))
      = s.sub (s.mul (prob1 sys) (s.log sys.w1))
          (s.mul (prob1 sys) (s.log (partFn sys))) := by
    rw [log_prob1_eq sys, s.mul_sub]
  have hB : s.add (s.mul (prob0 sys) (s.log (partFn sys)))
        (s.mul (prob1 sys) (s.log (partFn sys)))
      = s.log (partFn sys) := by
    rw [← s.mul_add, prob_sum_eq_one, s.one_mul]
  show s.neg (s.add (s.mul (prob0 sys) (s.log (prob0 sys)))
      (s.mul (prob1 sys) (s.log (prob1 sys)))) = _
  rw [e0, e1, ← sub_add_sub, hB, s.sub_eq_add_neg, s.neg_add, s.neg_neg,
    s.add_comm (s.neg _) (s.log _), ← s.sub_eq_add_neg]

end EntropyClosedForm

/-- A grand canonical two-state system: two positive grand
weights, two energies, two particle numbers, a positive
temperature, and a chemical potential. -/
structure GrandTwoState {R : Type u} (s : Scalars R) where
  g0 : R
  g1 : R
  E0 : R
  E1 : R
  N0 : R
  N1 : R
  T : R
  mu : R
  hg0 : s.lt s.zero g0
  hg1 : s.lt s.zero g1
  hT : s.lt s.zero T

section GrandDefs

variable {R : Type u} {s : Scalars R} (gsys : GrandTwoState s)

/-- The grand partition function `Xi = g0 + g1`. -/
def grandPartFn : R := s.add gsys.g0 gsys.g1

/-- Grand probability of state 0. -/
def grandProb0 : R := s.div gsys.g0 (grandPartFn gsys)

/-- Grand probability of state 1. -/
def grandProb1 : R := s.div gsys.g1 (grandPartFn gsys)

/-- Mean energy in the grand ensemble. -/
def grandMeanEnergy : R :=
  s.add (s.mul (grandProb0 gsys) gsys.E0) (s.mul (grandProb1 gsys) gsys.E1)

/-- Mean particle number in the grand ensemble. -/
def grandMeanParticle : R :=
  s.add (s.mul (grandProb0 gsys) gsys.N0) (s.mul (grandProb1 gsys) gsys.N1)

/-- Grand entropy, same Shannon form as the canonical entropy. -/
def grandEntropy : R :=
  s.neg (s.add (s.mul (grandProb0 gsys) (s.log (grandProb0 gsys)))
    (s.mul (grandProb1 gsys) (s.log (grandProb1 gsys))))

/-- The grand potential `Omega = (U - mu N) - T S`, the textbook
`Omega = U - T S - mu N` with the two subtractions grouped. -/
def grandPotential : R :=
  s.sub (s.sub (grandMeanEnergy gsys)
      (s.mul gsys.mu (grandMeanParticle gsys)))
    (s.mul gsys.T (grandEntropy gsys))

end GrandDefs

section GrandThms

variable {R : Type u} {s : Scalars R} (gsys : GrandTwoState s)

/-- The grand partition function is positive. -/
theorem grand_partition_pos : s.lt s.zero (grandPartFn gsys) :=
  s.add_pos_of_pos_of_nonneg gsys.g0 gsys.g1 gsys.hg0 (s.lt_le _ _ gsys.hg1)

/-- The grand partition function is nonzero. -/
theorem grand_partition_ne_zero : grandPartFn gsys ≠ s.zero :=
  Ne.symm (s.lt_ne _ _ (grand_partition_pos gsys))

/-- Both grand probabilities are nonnegative. -/
theorem grand_prob_nonneg :
    s.le s.zero (grandProb0 gsys) ∧ s.le s.zero (grandProb1 gsys) := by
  have hinv : s.le s.zero (s.inv (grandPartFn gsys)) :=
    s.lt_le _ _ (s.inv_pos _ (grand_partition_pos gsys))
  constructor
  · show s.le s.zero (s.div gsys.g0 (grandPartFn gsys))
    rw [s.div_eq_mul_inv]
    exact s.mul_nonneg _ _ (s.lt_le _ _ gsys.hg0) hinv
  · show s.le s.zero (s.div gsys.g1 (grandPartFn gsys))
    rw [s.div_eq_mul_inv]
    exact s.mul_nonneg _ _ (s.lt_le _ _ gsys.hg1) hinv

/-- Both grand probabilities are positive. -/
theorem grand_prob_pos :
    s.lt s.zero (grandProb0 gsys) ∧ s.lt s.zero (grandProb1 gsys) := by
  have hinv : s.lt s.zero (s.inv (grandPartFn gsys)) :=
    s.inv_pos _ (grand_partition_pos gsys)
  constructor
  · show s.lt s.zero (s.div gsys.g0 (grandPartFn gsys))
    rw [s.div_eq_mul_inv]
    exact s.mul_pos _ _ gsys.hg0 hinv
  · show s.lt s.zero (s.div gsys.g1 (grandPartFn gsys))
    rw [s.div_eq_mul_inv]
    exact s.mul_pos _ _ gsys.hg1 hinv

/-- Both grand probabilities are at most one. -/
theorem grand_prob_le_one :
    s.le (grandProb0 gsys) s.one ∧ s.le (grandProb1 gsys) s.one := by
  have hinv : s.le s.zero (s.inv (grandPartFn gsys)) :=
    s.lt_le _ _ (s.inv_pos _ (grand_partition_pos gsys))
  constructor
  · show s.le (s.div gsys.g0 (grandPartFn gsys)) s.one
    rw [s.div_eq_mul_inv]
    have hle : s.le gsys.g0 (grandPartFn gsys) :=
      le_self_add_of_nonneg gsys.g0 gsys.g1 (s.lt_le _ _ gsys.hg1)
    have h2 := s.mul_le_mul_of_nonneg gsys.g0 (grandPartFn gsys)
      (s.inv (grandPartFn gsys)) hinv hle
    have h3 : s.mul (s.inv (grandPartFn gsys)) (grandPartFn gsys) = s.one :=
      s.inv_mul_cancel _ (grand_partition_ne_zero gsys)
    rw [h3, s.mul_comm (s.inv (grandPartFn gsys)) gsys.g0] at h2
    exact h2
  · show s.le (s.div gsys.g1 (grandPartFn gsys)) s.one
    rw [s.div_eq_mul_inv]
    have hle : s.le gsys.g1 (grandPartFn gsys) := by
      have h := le_self_add_of_nonneg gsys.g1 gsys.g0 (s.lt_le _ _ gsys.hg0)
      rw [s.add_comm gsys.g1 gsys.g0] at h
      exact h
    have h2 := s.mul_le_mul_of_nonneg gsys.g1 (grandPartFn gsys)
      (s.inv (grandPartFn gsys)) hinv hle
    have h3 : s.mul (s.inv (grandPartFn gsys)) (grandPartFn gsys) = s.one :=
      s.inv_mul_cancel _ (grand_partition_ne_zero gsys)
    rw [h3, s.mul_comm (s.inv (grandPartFn gsys)) gsys.g1] at h2
    exact h2

/-- The grand probabilities sum to one. -/
theorem grand_prob_sum_eq_one :
    s.add (grandProb0 gsys) (grandProb1 gsys) = s.one := by
  show s.add (s.div gsys.g0 (grandPartFn gsys))
      (s.div gsys.g1 (grandPartFn gsys)) = s.one
  rw [s.div_eq_mul_inv, s.div_eq_mul_inv, ← s.mul_add]
  exact s.mul_inv_cancel _ (grand_partition_ne_zero gsys)

/-- A grand-probability-weighted value is the value itself. -/
theorem grand_prob_weighted (x : R) :
    s.add (s.mul (grandProb0 gsys) x) (s.mul (grandProb1 gsys) x) = x := by
  rw [← s.mul_add, grand_prob_sum_eq_one, s.one_mul]

/-- The ratio of grand probabilities is the ratio of grand weights:
this is the grand canonical weight ratio, the two states are
weighted by `g0 : g1` alone. -/
theorem grand_prob_ratio_eq_weight_ratio :
    s.div (grandProb0 gsys) (grandProb1 gsys) = s.div gsys.g0 gsys.g1 := by
  show s.div (s.div gsys.g0 (grandPartFn gsys))
      (s.div gsys.g1 (grandPartFn gsys)) = s.div gsys.g0 gsys.g1
  rw [s.div_eq_mul_inv, s.div_eq_mul_inv, s.div_eq_mul_inv,
    s.div_eq_mul_inv, s.inv_mul, s.inv_inv,
    s.mul_comm gsys.g0 (s.inv (grandPartFn gsys)),
    s.mul_assoc, ← s.mul_assoc gsys.g0 (s.inv gsys.g1) (grandPartFn gsys),
    s.mul_comm (s.inv (grandPartFn gsys)) _,
    s.mul_assoc, s.mul_inv_cancel _ (grand_partition_ne_zero gsys), s.mul_one]

/-- The grand entropy is nonnegative. -/
theorem grand_entropy_nonneg : s.le s.zero (grandEntropy gsys) := by
  have hlog0 : s.le (s.log (grandProb0 gsys)) s.zero :=
    s.log_nonpos _ (grand_prob_pos gsys).1 (grand_prob_le_one gsys).1
  have hlog1 : s.le (s.log (grandProb1 gsys)) s.zero :=
    s.log_nonpos _ (grand_prob_pos gsys).2 (grand_prob_le_one gsys).2
  have ht0 : s.le (s.mul (grandProb0 gsys) (s.log (grandProb0 gsys))) s.zero :=
    s.mul_nonpos _ _ (grand_prob_nonneg gsys).1 hlog0
  have ht1 : s.le (s.mul (grandProb1 gsys) (s.log (grandProb1 gsys))) s.zero :=
    s.mul_nonpos _ _ (grand_prob_nonneg gsys).2 hlog1
  have hsum : s.le (s.add (s.mul (grandProb0 gsys) (s.log (grandProb0 gsys)))
      (s.mul (grandProb1 gsys) (s.log (grandProb1 gsys)))) s.zero := by
    have h := s.add_le_add _ s.zero _ s.zero ht0 ht1
    rwa [s.add_zero] at h
  show s.le s.zero (s.neg (s.add
    (s.mul (grandProb0 gsys) (s.log (grandProb0 gsys)))
    (s.mul (grandProb1 gsys) (s.log (grandProb1 gsys)))))
  exact neg_nonneg_of_nonpos _ hsum

/-- The logarithm of the first grand probability splits:
`log q0 = log g0 - log Xi`. -/
theorem log_grand_prob0_eq :
    s.log (grandProb0 gsys)
      = s.sub (s.log gsys.g0) (s.log (grandPartFn gsys)) := by
  show s.log (s.div gsys.g0 (grandPartFn gsys))
    = s.sub (s.log gsys.g0) (s.log (grandPartFn gsys))
  rw [s.div_eq_mul_inv,
    s.log_mul gsys.g0 (s.inv (grandPartFn gsys)) gsys.hg0
      (s.inv_pos _ (grand_partition_pos gsys)),
    log_inv_eq_neg_log (grandPartFn gsys) (grand_partition_pos gsys),
    ← s.sub_eq_add_neg]

/-- The logarithm of the second grand probability splits:
`log q1 = log g1 - log Xi`. -/
theorem log_grand_prob1_eq :
    s.log (grandProb1 gsys)
      = s.sub (s.log gsys.g1) (s.log (grandPartFn gsys)) := by
  show s.log (s.div gsys.g1 (grandPartFn gsys))
    = s.sub (s.log gsys.g1) (s.log (grandPartFn gsys))
  rw [s.div_eq_mul_inv,
    s.log_mul gsys.g1 (s.inv (grandPartFn gsys)) gsys.hg1
      (s.inv_pos _ (grand_partition_pos gsys)),
    log_inv_eq_neg_log (grandPartFn gsys) (grand_partition_pos gsys),
    ← s.sub_eq_add_neg]

/-- The grand entropy in closed form:
`S = log Xi - (q0 log g0 + q1 log g1)`. -/
theorem grand_entropy_closed_form :
    grandEntropy gsys = s.sub (s.log (grandPartFn gsys))
      (s.add (s.mul (grandProb0 gsys) (s.log gsys.g0))
        (s.mul (grandProb1 gsys) (s.log gsys.g1))) := by
  have e0 : s.mul (grandProb0 gsys) (s.log (grandProb0 gsys))
      = s.sub (s.mul (grandProb0 gsys) (s.log gsys.g0))
          (s.mul (grandProb0 gsys) (s.log (grandPartFn gsys))) := by
    rw [log_grand_prob0_eq gsys, s.mul_sub]
  have e1 : s.mul (grandProb1 gsys) (s.log (grandProb1 gsys))
      = s.sub (s.mul (grandProb1 gsys) (s.log gsys.g1))
          (s.mul (grandProb1 gsys) (s.log (grandPartFn gsys))) := by
    rw [log_grand_prob1_eq gsys, s.mul_sub]
  have hB : s.add (s.mul (grandProb0 gsys) (s.log (grandPartFn gsys)))
        (s.mul (grandProb1 gsys) (s.log (grandPartFn gsys)))
      = s.log (grandPartFn gsys) := by
    rw [← s.mul_add, grand_prob_sum_eq_one, s.one_mul]
  show s.neg (s.add (s.mul (grandProb0 gsys) (s.log (grandProb0 gsys)))
      (s.mul (grandProb1 gsys) (s.log (grandProb1 gsys)))) = _
  rw [e0, e1, ← sub_add_sub, hB, s.sub_eq_add_neg, s.neg_add, s.neg_neg,
    s.add_comm (s.neg _) (s.log _), ← s.sub_eq_add_neg]

/-- The mean particle number lies between the two particle numbers. -/
theorem mean_particle_between (h : s.le gsys.N0 gsys.N1) :
    s.le gsys.N0 (grandMeanParticle gsys)
      ∧ s.le (grandMeanParticle gsys) gsys.N1 := by
  constructor
  · have hN0 : gsys.N0
        = s.add (s.mul (grandProb0 gsys) gsys.N0)
            (s.mul (grandProb1 gsys) gsys.N0) :=
      (grand_prob_weighted gsys gsys.N0).symm
    rw [hN0]
    show s.le (s.add (s.mul (grandProb0 gsys) gsys.N0)
        (s.mul (grandProb1 gsys) gsys.N0))
      (s.add (s.mul (grandProb0 gsys) gsys.N0)
        (s.mul (grandProb1 gsys) gsys.N1))
    exact s.add_le_add _ _ _ _ (s.le_refl _)
      (s.mul_le_mul_of_nonneg gsys.N0 gsys.N1 (grandProb1 gsys)
        (grand_prob_nonneg gsys).2 h)
  · have hN1 : gsys.N1
        = s.add (s.mul (grandProb0 gsys) gsys.N1)
            (s.mul (grandProb1 gsys) gsys.N1) :=
      (grand_prob_weighted gsys gsys.N1).symm
    rw [hN1]
    show s.le (s.add (s.mul (grandProb0 gsys) gsys.N0)
        (s.mul (grandProb1 gsys) gsys.N1))
      (s.add (s.mul (grandProb0 gsys) gsys.N1)
        (s.mul (grandProb1 gsys) gsys.N1))
    exact s.add_le_add _ _ _ _
      (s.mul_le_mul_of_nonneg gsys.N0 gsys.N1 (grandProb0 gsys)
        (grand_prob_nonneg gsys).1 h) (s.le_refl _)

/-- The grand potential identity: when the grand weights are the
grand Boltzmann factors, stated in multiplied form as
`T log g_i = -(E_i - mu N_i)`, the grand potential is
`Omega = -T log Xi`. -/
theorem grand_potential_eq_neg_T_log_partition
    (hlog0 : s.mul gsys.T (s.log gsys.g0)
      = s.neg (s.sub gsys.E0 (s.mul gsys.mu gsys.N0)))
    (hlog1 : s.mul gsys.T (s.log gsys.g1)
      = s.neg (s.sub gsys.E1 (s.mul gsys.mu gsys.N1))) :
    grandPotential gsys
      = s.neg (s.mul gsys.T (s.log (grandPartFn gsys))) := by
  have e0 : s.mul gsys.T (s.mul (grandProb0 gsys) (s.log gsys.g0))
      = s.neg (s.sub (s.mul (grandProb0 gsys) gsys.E0)
          (s.mul gsys.mu (s.mul (grandProb0 gsys) gsys.N0))) := by
    calc s.mul gsys.T (s.mul (grandProb0 gsys) (s.log gsys.g0))
        = s.mul (grandProb0 gsys) (s.mul gsys.T (s.log gsys.g0)) := by
          calc s.mul gsys.T (s.mul (grandProb0 gsys) (s.log gsys.g0))
              = s.mul (s.mul gsys.T (grandProb0 gsys)) (s.log gsys.g0) :=
                (s.mul_assoc _ _ _).symm
            _ = s.mul (s.mul (grandProb0 gsys) gsys.T) (s.log gsys.g0) := by
                rw [s.mul_comm gsys.T (grandProb0 gsys)]
            _ = s.mul (grandProb0 gsys) (s.mul gsys.T (s.log gsys.g0)) :=
                s.mul_assoc _ _ _
      _ = s.mul (grandProb0 gsys)
            (s.neg (s.sub gsys.E0 (s.mul gsys.mu gsys.N0))) := by rw [hlog0]
      _ = s.neg (s.mul (grandProb0 gsys)
            (s.sub gsys.E0 (s.mul gsys.mu gsys.N0))) := (s.mul_neg _ _).symm
      _ = s.neg (s.sub (s.mul (grandProb0 gsys) gsys.E0)
            (s.mul (grandProb0 gsys) (s.mul gsys.mu gsys.N0))) := by
          rw [s.mul_sub]
      _ = s.neg (s.sub (s.mul (grandProb0 gsys) gsys.E0)
            (s.mul gsys.mu (s.mul (grandProb0 gsys) gsys.N0))) := by
          have hB : s.mul (grandProb0 gsys) (s.mul gsys.mu gsys.N0)
              = s.mul gsys.mu (s.mul (grandProb0 gsys) gsys.N0) :=
            calc s.mul (grandProb0 gsys) (s.mul gsys.mu gsys.N0)
              = s.mul (s.mul (grandProb0 gsys) gsys.mu) gsys.N0 :=
                (s.mul_assoc _ _ _).symm
            _ = s.mul (s.mul gsys.mu (grandProb0 gsys)) gsys.N0 := by
                rw [s.mul_comm (grandProb0 gsys) gsys.mu]
            _ = s.mul gsys.mu (s.mul (grandProb0 gsys) gsys.N0) :=
                s.mul_assoc _ _ _
          rw [hB]
  have e1 : s.mul gsys.T (s.mul (grandProb1 gsys) (s.log gsys.g1))
      = s.neg (s.sub (s.mul (grandProb1 gsys) gsys.E1)
          (s.mul gsys.mu (s.mul (grandProb1 gsys) gsys.N1))) := by
    calc s.mul gsys.T (s.mul (grandProb1 gsys) (s.log gsys.g1))
        = s.mul (grandProb1 gsys) (s.mul gsys.T (s.log gsys.g1)) := by
          calc s.mul gsys.T (s.mul (grandProb1 gsys) (s.log gsys.g1))
              = s.mul (s.mul gsys.T (grandProb1 gsys)) (s.log gsys.g1) :=
                (s.mul_assoc _ _ _).symm
            _ = s.mul (s.mul (grandProb1 gsys) gsys.T) (s.log gsys.g1) := by
                rw [s.mul_comm gsys.T (grandProb1 gsys)]
            _ = s.mul (grandProb1 gsys) (s.mul gsys.T (s.log gsys.g1)) :=
                s.mul_assoc _ _ _
      _ = s.mul (grandProb1 gsys)
            (s.neg (s.sub gsys.E1 (s.mul gsys.mu gsys.N1))) := by rw [hlog1]
      _ = s.neg (s.mul (grandProb1 gsys)
            (s.sub gsys.E1 (s.mul gsys.mu gsys.N1))) := (s.mul_neg _ _).symm
      _ = s.neg (s.sub (s.mul (grandProb1 gsys) gsys.E1)
            (s.mul (grandProb1 gsys) (s.mul gsys.mu gsys.N1))) := by
          rw [s.mul_sub]
      _ = s.neg (s.sub (s.mul (grandProb1 gsys) gsys.E1)
            (s.mul gsys.mu (s.mul (grandProb1 gsys) gsys.N1))) := by
          have hB : s.mul (grandProb1 gsys) (s.mul gsys.mu gsys.N1)
              = s.mul gsys.mu (s.mul (grandProb1 gsys) gsys.N1) :=
            calc s.mul (grandProb1 gsys) (s.mul gsys.mu gsys.N1)
              = s.mul (s.mul (grandProb1 gsys) gsys.mu) gsys.N1 :=
                (s.mul_assoc _ _ _).symm
            _ = s.mul (s.mul gsys.mu (grandProb1 gsys)) gsys.N1 := by
                rw [s.mul_comm (grandProb1 gsys) gsys.mu]
            _ = s.mul gsys.mu (s.mul (grandProb1 gsys) gsys.N1) :=
                s.mul_assoc _ _ _
          rw [hB]
  have hTA : s.mul gsys.T
        (s.add (s.mul (grandProb0 gsys) (s.log gsys.g0))
          (s.mul (grandProb1 gsys) (s.log gsys.g1)))
      = s.neg (s.sub (grandMeanEnergy gsys)
          (s.mul gsys.mu (grandMeanParticle gsys))) := by
    calc s.mul gsys.T
          (s.add (s.mul (grandProb0 gsys) (s.log gsys.g0))
            (s.mul (grandProb1 gsys) (s.log gsys.g1)))
        = s.add (s.mul gsys.T (s.mul (grandProb0 gsys) (s.log gsys.g0)))
            (s.mul gsys.T (s.mul (grandProb1 gsys) (s.log gsys.g1))) :=
          s.add_mul _ _ _
      _ = s.add (s.neg (s.sub (s.mul (grandProb0 gsys) gsys.E0)
              (s.mul gsys.mu (s.mul (grandProb0 gsys) gsys.N0))))
            (s.neg (s.sub (s.mul (grandProb1 gsys) gsys.E1)
              (s.mul gsys.mu (s.mul (grandProb1 gsys) gsys.N1)))) := by
          rw [e0, e1]
      _ = s.neg (s.add (s.sub (s.mul (grandProb0 gsys) gsys.E0)
              (s.mul gsys.mu (s.mul (grandProb0 gsys) gsys.N0)))
            (s.sub (s.mul (grandProb1 gsys) gsys.E1)
              (s.mul gsys.mu (s.mul (grandProb1 gsys) gsys.N1)))) :=
          (s.neg_add _ _).symm
      _ = s.neg (s.sub
            (s.add (s.mul (grandProb0 gsys) gsys.E0)
              (s.mul (grandProb1 gsys) gsys.E1))
            (s.add (s.mul gsys.mu (s.mul (grandProb0 gsys) gsys.N0))
              (s.mul gsys.mu (s.mul (grandProb1 gsys) gsys.N1)))) := by
          rw [← sub_add_sub]
      _ = s.neg (s.sub (grandMeanEnergy gsys)
            (s.mul gsys.mu (grandMeanParticle gsys))) := by
          have hE : s.add (s.mul (grandProb0 gsys) gsys.E0)
                (s.mul (grandProb1 gsys) gsys.E1)
              = grandMeanEnergy gsys := rfl
          have hN : s.add (s.mul gsys.mu (s.mul (grandProb0 gsys) gsys.N0))
                (s.mul gsys.mu (s.mul (grandProb1 gsys) gsys.N1))
              = s.mul gsys.mu (grandMeanParticle gsys) := by
            show s.add (s.mul gsys.mu (s.mul (grandProb0 gsys) gsys.N0))
                (s.mul gsys.mu (s.mul (grandProb1 gsys) gsys.N1))
              = s.mul gsys.mu
                  (s.add (s.mul (grandProb0 gsys) gsys.N0)
                    (s.mul (grandProb1 gsys) gsys.N1))
            rw [← s.add_mul]
          rw [hE, hN]
  have hTS : s.mul gsys.T (grandEntropy gsys)
      = s.add (s.mul gsys.T (s.log (grandPartFn gsys)))
          (s.sub (grandMeanEnergy gsys)
            (s.mul gsys.mu (grandMeanParticle gsys))) := by
    calc s.mul gsys.T (grandEntropy gsys)
        = s.mul gsys.T (s.sub (s.log (grandPartFn gsys))
            (s.add (s.mul (grandProb0 gsys) (s.log gsys.g0))
              (s.mul (grandProb1 gsys) (s.log gsys.g1)))) := by
          rw [grand_entropy_closed_form gsys]
      _ = s.sub (s.mul gsys.T (s.log (grandPartFn gsys)))
            (s.mul gsys.T
              (s.add (s.mul (grandProb0 gsys) (s.log gsys.g0))
                (s.mul (grandProb1 gsys) (s.log gsys.g1)))) :=
          s.mul_sub _ _ _
      _ = s.sub (s.mul gsys.T (s.log (grandPartFn gsys)))
            (s.neg (s.sub (grandMeanEnergy gsys)
              (s.mul gsys.mu (grandMeanParticle gsys)))) := by rw [hTA]
      _ = s.add (s.mul gsys.T (s.log (grandPartFn gsys)))
            (s.sub (grandMeanEnergy gsys)
              (s.mul gsys.mu (grandMeanParticle gsys))) := by
          rw [s.sub_eq_add_neg, s.neg_neg]
  show grandPotential gsys
    = s.neg (s.mul gsys.T (s.log (grandPartFn gsys)))
  show s.sub (s.sub (grandMeanEnergy gsys)
        (s.mul gsys.mu (grandMeanParticle gsys)))
      (s.mul gsys.T (grandEntropy gsys))
    = s.neg (s.mul gsys.T (s.log (grandPartFn gsys)))
  rw [hTS]
  calc s.sub (s.sub (grandMeanEnergy gsys)
          (s.mul gsys.mu (grandMeanParticle gsys)))
        (s.add (s.mul gsys.T (s.log (grandPartFn gsys)))
          (s.sub (grandMeanEnergy gsys)
            (s.mul gsys.mu (grandMeanParticle gsys))))
      = s.add (s.sub (grandMeanEnergy gsys)
          (s.mul gsys.mu (grandMeanParticle gsys)))
          (s.neg (s.add (s.mul gsys.T (s.log (grandPartFn gsys)))
            (s.sub (grandMeanEnergy gsys)
              (s.mul gsys.mu (grandMeanParticle gsys))))) :=
        s.sub_eq_add_neg _ _
    _ = s.add (s.sub (grandMeanEnergy gsys)
          (s.mul gsys.mu (grandMeanParticle gsys)))
          (s.add (s.neg (s.mul gsys.T (s.log (grandPartFn gsys))))
            (s.neg (s.sub (grandMeanEnergy gsys)
              (s.mul gsys.mu (grandMeanParticle gsys))))) := by
        rw [s.neg_add]
    _ = s.add (s.add (s.neg (s.mul gsys.T (s.log (grandPartFn gsys))))
            (s.neg (s.sub (grandMeanEnergy gsys)
              (s.mul gsys.mu (grandMeanParticle gsys)))))
          (s.sub (grandMeanEnergy gsys)
            (s.mul gsys.mu (grandMeanParticle gsys))) :=
        s.add_comm _ _
    _ = s.add (s.neg (s.mul gsys.T (s.log (grandPartFn gsys))))
          (s.add (s.neg (s.sub (grandMeanEnergy gsys)
              (s.mul gsys.mu (grandMeanParticle gsys))))
            (s.sub (grandMeanEnergy gsys)
              (s.mul gsys.mu (grandMeanParticle gsys)))) :=
        s.add_assoc _ _ _
    _ = s.add (s.neg (s.mul gsys.T (s.log (grandPartFn gsys)))) s.zero := by
        rw [s.neg_add_cancel]
    _ = s.neg (s.mul gsys.T (s.log (grandPartFn gsys))) := s.add_zero _

end GrandThms


#print axioms partition_pos
#print axioms prob_nonneg
#print axioms prob_le_one
#print axioms prob_sum_eq_one
#print axioms boltzmann_ratio
#print axioms entropy_nonneg
#print axioms free_energy_eq
#print axioms mean_energy_between
#print axioms variance_nonneg
#print axioms variance_eq
#print axioms ideal_gas_rearranged
#print axioms log_mul_eq
#print axioms log_mono_thm
#print axioms two_pos
#print axioms neg_add_cancel_thm
#print axioms neg_zero_thm
#print axioms mul_zero_thm
#print axioms zero_mul_thm
#print axioms mul_eq_zero_thm
#print axioms inv_one_thm
#print axioms le_trans_thm
#print axioms le_total_thm
#print axioms lt_trans_thm
#print axioms lt_of_le_of_lt_thm
#print axioms lt_of_lt_of_le_thm
#print axioms inv_nonneg_thm
#print axioms log_one_thm

#print axioms log_inv_eq_neg_log
#print axioms log_prob0_eq
#print axioms log_prob1_eq
#print axioms entropy_closed_form
#print axioms grand_partition_pos
#print axioms grand_partition_ne_zero
#print axioms grand_prob_nonneg
#print axioms grand_prob_pos
#print axioms grand_prob_le_one
#print axioms grand_prob_sum_eq_one
#print axioms grand_prob_weighted
#print axioms grand_prob_ratio_eq_weight_ratio
#print axioms grand_entropy_nonneg
#print axioms log_grand_prob0_eq
#print axioms log_grand_prob1_eq
#print axioms grand_entropy_closed_form
#print axioms mean_particle_between
#print axioms grand_potential_eq_neg_T_log_partition

end LeanThermo
