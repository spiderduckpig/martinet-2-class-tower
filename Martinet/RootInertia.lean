module

public import Martinet.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Inertia on the five square roots

Inertia moving the square root of a prime discriminant −p can only lie
above p. Using (1 + √−p)/2 here includes the dyadic primes.
-/

noncomputable section
open NumberField Polynomial
open scoped NumberField Pointwise

namespace Martinet

theorem ramPrime_prime (i : Fin 5) : (ramPrime i).Prime := by
  revert i
  decide +kernel

theorem ramPrime_coprime : ∀ i j, i ≠ j → Nat.Coprime (ramPrime i) (ramPrime j) := by
  decide +kernel

theorem ramPrime_odd : ∀ i, ramPrime i = 2 * (ramPrime i / 2) + 1 := by
  decide +kernel

theorem ramPrime_quarter : ∀ i, ramPrime i + 1 = 4 * ((ramPrime i + 1) / 4) := by
  decide +kernel

/-- Inertia is detected by its action on the five specified radicals. -/
structure Radicals (M : Type) [Field M] [NumberField M] where
  r : Fin 5 → M
  sq : ∀ i, (r i)^2 = -(ramPrime i : M)
  detects : ∀ P : Ideal (𝓞 M), P.IsMaximal → ∀ σ : Gal(M/ℚ), σ ∈ P.inertia Gal(M/ℚ) →
    (∀ i, σ (r i) = r i) → σ = 1

namespace Radicals

variable {M : Type} [Field M] [NumberField M] (R : Radicals M)

lemma root_ne_zero (i : Fin 5) : R.r i ≠ 0 := by
  intro h
  have hp : (ramPrime i : M) ≠ 0 := Nat.cast_ne_zero.mpr (ramPrime_prime i).ne_zero
  simpa [h, hp] using R.sq i

lemma root_ne_neg (i : Fin 5) : R.r i ≠ -R.r i := by
  intro h
  apply R.root_ne_zero i
  have : 2 * R.r i = 0 := by rw [two_mul, ← sub_neg_eq_add, ← h, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (by norm_num)


lemma root_or_neg (σ : Gal(M/ℚ)) (i : Fin 5) :
    σ (R.r i) = R.r i ∨ σ (R.r i) = -R.r i := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, R.sq, map_neg, map_natCast]

lemma root_integral (i : Fin 5) : IsIntegral ℤ (R.r i) := by
  refine ⟨X^2 - C (-(ramPrime i : ℤ)), monic_X_pow_sub ?_, ?_⟩
  · exact degree_C_le.trans_lt (by norm_num)
  · rw [← aeval_def, map_sub, map_pow, aeval_X, aeval_C, map_neg, map_natCast,
      R.sq, sub_self]

/-- The integral translate removes the spurious factor of two in a
difference of conjugates. -/
lemma half_integral (i : Fin 5) : IsIntegral ℤ ((R.r i + 1) / 2) := by
  let m := (ramPrime i + 1) / 4
  have hm : (ramPrime i : M) + 1 = 4 * (m : M) := by
    exact_mod_cast ramPrime_quarter i
  refine ⟨X^2 - (X - C (m : ℤ)), monic_X_pow_sub ?_, ?_⟩
  · rw [degree_X_sub_C]
    norm_num
  · rw [← aeval_def, map_sub, map_pow, map_sub, aeval_X, aeval_C, map_natCast]
    linear_combination (R.sq i - hm) / 4

lemma prime_mem_of_moves {P : Ideal (𝓞 M)} {σ : Gal(M/ℚ)}
    (hσ : σ ∈ P.inertia Gal(M/ℚ)) {i : Fin 5} (h : σ (R.r i) ≠ R.r i) :
    (ramPrime i : 𝓞 M) ∈ P := by
  let z : 𝓞 M := ⟨(R.r i + 1) / 2, R.half_integral i⟩
  have hz : σ • z - z ∈ P := hσ z
  have he : ((σ • z - z : 𝓞 M) : M) = -R.r i := by
    change σ ((R.r i + 1) / 2) - (R.r i + 1) / 2 = _
    rw [map_div₀, map_add, map_one, map_ofNat, (R.root_or_neg σ i).resolve_left h]
    ring
  have he' : -((σ • z - z)^2) = (ramPrime i : 𝓞 M) := by
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap] at he ⊢
    rw [map_neg, map_pow, he, neg_sq, R.sq, neg_neg, map_natCast]
  rw [← he', _root_.sq]
  exact P.neg_mem (P.mul_mem_left _ hz)

lemma liesOver_of_moves {P : Ideal (𝓞 M)} [hP : P.IsMaximal] {σ : Gal(M/ℚ)}
    (hσ : σ ∈ P.inertia Gal(M/ℚ)) {i : Fin 5} (h : σ (R.r i) ≠ R.r i) :
    P.LiesOver (Ideal.span {(ramPrime i : ℤ)}) := by
  apply (Ideal.liesOver_span_iff hP.ne_top
    (Nat.prime_iff_prime_int.mp (ramPrime_prime i))).mpr
  rw [map_natCast]
  exact R.prime_mem_of_moves hσ h

lemma fixes_other {P : Ideal (𝓞 M)} [P.IsMaximal] {i : Fin 5} (hp : (ramPrime i : 𝓞 M) ∈ P)
    {σ : Gal(M/ℚ)} (hσ : σ ∈ P.inertia Gal(M/ℚ)) {j : Fin 5} (hij : i ≠ j) :
    σ (R.r j) = R.r j := by
  by_contra h
  have hcop : IsCoprime (ramPrime i : 𝓞 M) (ramPrime j : 𝓞 M) := by
    simpa using (ramPrime_coprime i j hij).isCoprime.map (Int.castRingHom (𝓞 M))
  exact Ideal.IsPrime.notMem_of_isCoprime_of_mem hcop hp (R.prime_mem_of_moves hσ h)

include R

/-- At a fixed prime there is at most one nonidentity inertia element. -/
lemma inertia_unique {P : Ideal (𝓞 M)} [hP : P.IsMaximal] {x y : Gal(M/ℚ)}
    (hx : x ∈ P.inertia Gal(M/ℚ)) (hy : y ∈ P.inertia Gal(M/ℚ))
    (hx' : x ≠ 1) (hy' : y ≠ 1) : x = y := by
  obtain ⟨i, hi⟩ := not_forall.mp (mt (R.detects P hP x hx) hx')
  have hp := R.prime_mem_of_moves hx hi
  have hyi : y (R.r i) ≠ R.r i := by
    intro he
    apply hy'
    apply R.detects P hP y hy
    intro j
    by_cases hij : i = j
    · rwa [← hij]
    exact R.fixes_other hp hy hij
  apply inv_mul_eq_one.mp
  apply R.detects P hP _ ((P.inertia Gal(M/ℚ)).mul_mem
    ((P.inertia Gal(M/ℚ)).inv_mem hx) hy)
  intro j
  change x.symm (y (R.r j)) = R.r j
  apply x.symm_apply_eq.mpr
  by_cases hij : i = j
  · subst j
    rw [(R.root_or_neg y i).resolve_left hyi, (R.root_or_neg x i).resolve_left hi]
  rw [R.fixes_other hp hx hij, R.fixes_other hp hy hij]

lemma inertia_involution {P : Ideal (𝓞 M)} [P.IsMaximal] {x : Gal(M/ℚ)}
    (hx : x ∈ P.inertia Gal(M/ℚ)) (hx' : x ≠ 1) : x ^ 2 = 1 := by
  have h := R.inertia_unique hx ((P.inertia Gal(M/ℚ)).inv_mem hx) hx' (inv_ne_one.mpr hx')
  rw [_root_.sq, ← eq_inv_iff_mul_eq_one]
  exact h

lemma inertia_commute {P : Ideal (𝓞 M)} [P.IsMaximal] {x f : Gal(M/ℚ)}
    (hx : x ∈ P.inertia Gal(M/ℚ)) (hx' : x ≠ 1)
    (hf : f ∈ MulAction.stabilizer Gal(M/ℚ) P) : Commute x f := by
  have hfx : MulAut.conj f x ∈ P.inertia Gal(M/ℚ) := by
    have hm : MulAut.conj f x ∈ (f • P).inertia Gal(M/ℚ) := by
      rw [Ideal.inertia_smul]
      exact ⟨x, hx, rfl⟩
    rwa [MulAction.mem_stabilizer_iff.mp hf] at hm
  have he : f * x * f⁻¹ = x :=
    R.inertia_unique hfx hx (by simpa using hx') hx'
  exact (mul_inv_eq_iff_eq_mul.mp he).symm

end Radicals
end Martinet
