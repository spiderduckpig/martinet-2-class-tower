module

public import Martinet.Basic
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The imaginary quadratic example -/

open NumberField

namespace Martinet

/-- A negative square in a number field rules out every real place. -/
theorem totallyComplex_of_radicand {K : Type} [Field K]
    (hD : ∃ t : K, t ^ 2 = -766227) : NumberField.IsTotallyComplex K := by
  obtain ⟨t, ht⟩ := hD
  constructor
  intro w
  apply InfinitePlace.not_isReal_iff_isComplex.mp
  intro hw
  let φ : K →+* ℝ := InfinitePlace.embedding_of_isReal hw
  have h := congrArg φ ht
  rw [map_pow, map_neg, map_ofNat] at h
  linarith [sq_nonneg (φ t)]

/-- The concrete quadratic algebra is a field because its defining
polynomial has no rational root. -/
theorem exists_field :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Algebra.IsQuadraticExtension ℚ K ∧ NumberField.IsTotallyComplex K ∧
      ∃ t : K, t ^ 2 = -766227 := by
  let : Fact (∀ x : ℚ, x ^ 2 ≠ -766227 + 0 * x) := ⟨by
    intro x h
    linarith [sq_nonneg x]⟩
  let K := QuadraticAlgebra ℚ (-766227) 0
  let : NumberField K := NumberField.of_module_finite ℚ K
  have hD : ∃ t : K, t ^ 2 = -766227 := by
    refine ⟨QuadraticAlgebra.omega, ?_⟩
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp
  exact ⟨K, inferInstance, inferInstance, inferInstance, totallyComplex_of_radicand hD, hD⟩

end Martinet
