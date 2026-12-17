module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open NumberField Algebra Polynomial

namespace Martinet.Rank

variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

/-- Quadraticity passes to the ring of integers. -/
scoped instance intQuadratic : IsQuadraticExtension ℤ (𝓞 K) where
  finrank_eq_two' := by
    rw [RingOfIntegers.rank, IsQuadraticExtension.finrank_eq_two ℚ K]

lemma squarefreeD : Squarefree (766227 : ℕ) := by decide +kernel

lemma quadratic (x : 𝓞 K) :
    x^2 = (trace ℤ (𝓞 K) x : 𝓞 K) * x - (norm ℤ x : 𝓞 K) := by
  simpa only [zsmul_eq_mul, algebraMap_int_eq, Int.coe_castRingHom] using
    IsQuadraticExtension.sq_eq_trace_smul_sub_norm ℤ x

lemma trace_int (n : ℤ) :
    trace ℤ (𝓞 K) (n : 𝓞 K) = 2 * n := by
  change trace ℤ (𝓞 K) (algebraMap ℤ (𝓞 K) n) = _
  rw [trace_algebraMap, IsQuadraticExtension.finrank_eq_two, nsmul_eq_mul, Nat.cast_ofNat]

lemma norm_int (n : ℤ) :
    norm ℤ (n : 𝓞 K) = n^2 := by
  change norm ℤ (algebraMap ℤ (𝓞 K) n) = _
  rw [Algebra.norm_algebraMap, IsQuadraticExtension.finrank_eq_two]

omit [NumberField K] [IsQuadraticExtension ℚ K] in
lemma trace_mul_int (n : ℤ) (x : 𝓞 K) :
    trace ℤ (𝓞 K) ((n : 𝓞 K) * x) = n * trace ℤ (𝓞 K) x := by
  rw [← zsmul_eq_mul, map_smul, smul_eq_mul]

lemma trace_sq (x : 𝓞 K) :
    trace ℤ (𝓞 K) (x^2) = (trace ℤ (𝓞 K) x)^2 - 2 * norm ℤ x := by
  rw [quadratic x, map_sub, trace_mul_int, trace_int, sq]

lemma trace_product (x y : 𝓞 K) :
    trace ℤ (𝓞 K) (x*y) = trace ℤ (𝓞 K) x * trace ℤ (𝓞 K) y +
      norm ℤ x + norm ℤ y - norm ℤ (x+y) := by
  have h := trace_sq (x+y)
  rw [add_sq, map_add, map_add, mul_assoc, two_mul, map_add,
    trace_sq x, trace_sq y, map_add] at h
  linarith

lemma polar (x y : 𝓞 K) :
    2*x*y = (trace ℤ (𝓞 K) x : 𝓞 K) * y + (trace ℤ (𝓞 K) y : 𝓞 K) * x +
      (trace ℤ (𝓞 K) (x*y) : 𝓞 K) - (trace ℤ (𝓞 K) x : 𝓞 K) * trace ℤ (𝓞 K) y := by
  rw [trace_product]
  push_cast
  have h := quadratic (x+y)
  rw [map_add, Int.cast_add] at h
  linear_combination h - quadratic x - quadratic y

omit [IsQuadraticExtension ℚ K] in
/-- Integral generator with discriminant -766227. -/
lemma generator (hD : ∃ t : K, t^2 = -766227) :
    ∃ w : 𝓞 K, (2*w-1)^2 = -766227 := by
  obtain ⟨t, ht⟩ := hD
  let w := (t+1)/2
  have hi : IsIntegral ℤ w := by
    refine ⟨X^2 - (X - C 191557), monic_X_pow_sub ?_, ?_⟩
    · rw [degree_X_sub_C]
      norm_num
    · rw [← aeval_def, map_sub, map_pow, map_sub, aeval_X, aeval_C, map_ofNat]
      dsimp [w]
      linear_combination ht / 4
  let a : 𝓞 K := ⟨w, hi⟩
  have ha : algebraMap (𝓞 K) K a = w := rfl
  refine ⟨a, ?_⟩
  rw [two_mul]
  apply RingOfIntegers.ext
  simp only [map_sub, map_add, map_one, map_pow, map_neg,
    map_ofNat, ha]
  dsimp [w]
  linear_combination ht

lemma trace_t {t : 𝓞 K} (ht : t^2 = -766227) : trace ℤ (𝓞 K) t = 0 := by
  have ht' : t^2 = ((-766227 : ℤ) : 𝓞 K) := by simpa
  have hn := congrArg (norm ℤ) ht'
  rw [map_pow, norm_int] at hn
  have h := trace_sq t
  rw [ht', trace_int] at h
  have hle : norm ℤ t ≤ 766227 := by nlinarith
  nlinarith [sq_nonneg (trace ℤ (𝓞 K) t)]

lemma trace_w {w : 𝓞 K} (hw : (2*w-1)^2 = -766227) : trace ℤ (𝓞 K) w = 1 := by
  have h := trace_t hw
  rw [map_sub, two_mul, map_add] at h
  have h1 : trace ℤ (𝓞 K) 1 = 2 := by simpa using trace_int (K := K) 1
  linarith

lemma norm_form {t : 𝓞 K} (ht : t^2 = -766227) (x : 𝓞 K) :
    ∃ b : ℤ, 4 * norm ℤ x = (trace ℤ (𝓞 K) x)^2 + 766227*b^2 := by
  have hx : (2*x - (trace ℤ (𝓞 K) x : 𝓞 K))^2 =
      (trace ℤ (𝓞 K) x : 𝓞 K)^2 - 4*(norm ℤ x : 𝓞 K) := by
    linear_combination 4 * quadratic x
  have hxt : (2*x - (trace ℤ (𝓞 K) x : 𝓞 K)) * t =
      (trace ℤ (𝓞 K) (x*t) : 𝓞 K) := by
    have h := polar x t
    rw [trace_t ht, Int.cast_zero] at h
    linear_combination h
  have h : (trace ℤ (𝓞 K) (x*t))^2 = 766227 * (4 * norm ℤ x - (trace ℤ (𝓞 K) x)^2) := by
    apply Int.cast_injective (α := 𝓞 K)
    push_cast
    rw [← hxt, mul_pow, ht, hx]
    ring
  have hsf : Squarefree (766227 : ℤ) := by
    simpa using Int.squarefree_natCast.mpr squarefreeD
  obtain ⟨b,hb⟩ := (hsf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp (Dvd.intro _ h.symm)
  refine ⟨b,?_⟩
  rw [hb] at h
  linarith

lemma norm_nonneg {t : 𝓞 K} (ht : t^2 = -766227) (x : 𝓞 K) :
    0 ≤ norm ℤ x := by
  obtain ⟨b,h⟩ := norm_form ht x
  nlinarith [sq_nonneg (trace ℤ (𝓞 K) x), sq_nonneg b]

lemma small_norm_square {t : 𝓞 K} (ht : t^2 = -766227) (x : 𝓞 K)
    (hx : norm ℤ x ≤ 7161) : ∃ a : ℤ, norm ℤ x = a^2 := by
  obtain ⟨b,hb⟩ := norm_form ht x
  have hb0 : b = 0 := by
    by_contra h
    have h' : b^2 ≥ 1 := by
      rcases lt_or_gt_of_ne h with ha|ha <;> nlinarith
    nlinarith [sq_nonneg (trace ℤ (𝓞 K) x)]
  subst b
  have hs : (trace ℤ (𝓞 K) x)^2 = 4 * norm ℤ x := by linarith
  obtain ⟨a,ha⟩ := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow (n := 2)
    (a := trace ℤ (𝓞 K) x) (by rw [hs]; exact dvd_mul_of_dvd_left (by norm_num) _)
  rw [ha] at hs
  norm_num at hs
  exact ⟨a, by nlinarith⟩

/-- In a quadratic order, a square divisible by p has trace divisible by p. -/
lemma dvd_trace {p : ℕ} (hp : p.Prime) {x : 𝓞 K} (hx : (p : 𝓞 K) ∣ x^2) :
    (p : ℤ) ∣ trace ℤ (𝓞 K) x := by
  have hpp := Nat.prime_iff_prime_int.mp hp
  rw [← Int.cast_natCast] at hx
  obtain ⟨a,ha⟩ := hx
  have hn : (p : ℤ) ∣ norm ℤ x := by
    apply hpp.dvd_of_dvd_pow (n := 2)
    rw [← map_pow, ha, _root_.map_mul, norm_int, sq]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  apply hpp.dvd_of_dvd_pow (n := 2)
  rw [show (trace ℤ (𝓞 K) x)^2 = trace ℤ (𝓞 K) (x^2) + 2 * norm ℤ x by
    rw [trace_sq, sub_add_cancel], ha, trace_mul_int]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hn _)

/-- Direct separability argument for all p not dividing the discriminant,
including the dyadic prime. -/
lemma dvd_of_dvd_sq {w : 𝓞 K} (hw : (2*w-1)^2 = -766227)
    {p : ℕ} (hp : p.Prime) (hn : ¬ p ∣ 766227)
    {x : 𝓞 K} (hx : (p : 𝓞 K) ∣ x^2) : (p : 𝓞 K) ∣ x := by
  have hxw : (p : 𝓞 K) ∣ (x*w)^2 := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_left hx _
  have h1 : (p : 𝓞 K) ∣ (trace ℤ (𝓞 K) x : 𝓞 K) := by
    simpa only [Int.cast_natCast] using Int.cast_dvd_cast (α := 𝓞 K) _ _ (dvd_trace hp hx)
  have h2 : (p : 𝓞 K) ∣ (trace ℤ (𝓞 K) (x*w) : 𝓞 K) := by
    simpa only [Int.cast_natCast] using Int.cast_dvd_cast (α := 𝓞 K) _ _ (dvd_trace hp hxw)
  have h3 : (p : 𝓞 K) ∣ (2*w-1) * x := by
    have he : (2*w-1)*x =
        (trace ℤ (𝓞 K) x : 𝓞 K) * (w-1) + (trace ℤ (𝓞 K) (x*w) : 𝓞 K) := by
      have h := polar x w
      rw [trace_w hw, Int.cast_one] at h
      linear_combination h
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) h2
  have h4 : (p : 𝓞 K) ∣ 766227 * x := by
    have h : (p : 𝓞 K) ∣ (2*w-1)^2*x := by
      rw [sq, mul_assoc]
      exact dvd_mul_of_dvd_right h3 _
    rwa [hw, neg_mul, dvd_neg] at h
  have hcop : IsCoprime (p : 𝓞 K) 766227 := by
    simpa using ((hp.coprime_iff_not_dvd.mpr hn).isCoprime.map (Int.castRingHom (𝓞 K)))
  exact hcop.dvd_of_dvd_mul_left h4

end Martinet.Rank
