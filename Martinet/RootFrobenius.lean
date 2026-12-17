module

public import Martinet.RootInertia
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section

/-!
# Frobenius on the negative prime discriminants

The calculation for the ordered tuple 31, 7, 107, 11, 3 is an integer
divisibility test. Its interpretation uses the actual residue field at
each chosen prime of the Galois extension.
-/

noncomputable section
open NumberField
open scoped NumberField Pointwise

namespace Martinet

def rowSign (i j : Fin 5) : ℤ :=
  if j = i + 1 ∨ j = i + 2 then -1 else 1

theorem rowSign_sq (i j : Fin 5) : rowSign i j ^ 2 = 1 := by
  unfold rowSign
  split <;> norm_num

/-- Euler's computation on each of the twenty off-diagonal entries. -/
theorem row_residues : ∀ i j, i ≠ j →
    (ramPrime i : ℤ) ∣ (-(ramPrime j : ℤ)) ^ (ramPrime i / 2) - rowSign i j := by
  decide +kernel

theorem row_coprime : ∀ i j, i ≠ j → Nat.Coprime (ramPrime i) (4 * ramPrime j) := by
  decide +kernel

namespace Radicals

variable {M : Type} [Field M] [NumberField M] (R : Radicals M)

omit [NumberField M] in
private lemma root_eq_of_congruent {i j : Fin 5} (hij : i ≠ j)
    {P : Ideal (𝓞 M)} [P.IsMaximal] (hp : (ramPrime i : 𝓞 M) ∈ P)
    {x y : 𝓞 M} (hx : x^2 = -(ramPrime j : 𝓞 M)) (hy : y^2 = -(ramPrime j : 𝓞 M))
    (hxy : x-y ∈ P) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hy.symm) with h | h
  · exact h
  have hcop : IsCoprime (ramPrime i : 𝓞 M) ((4 * ramPrime j : ℕ) : 𝓞 M) := by
    simpa using (row_coprime i j hij).isCoprime.map (Int.castRingHom (𝓞 M))
  exfalso
  apply Ideal.IsPrime.notMem_of_isCoprime_of_mem hcop hp
  have h4 : ((4 * ramPrime j : ℕ) : 𝓞 M) = -((x-y)^2) := by
    rw [h, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination 4 * hy
  rw [h4, _root_.sq]
  exact P.neg_mem (P.mul_mem_left _ hxy)

omit [NumberField M] in
private lemma residue_power {i j : Fin 5} (hij : i ≠ j)
    {P : Ideal (𝓞 M)} (hp : (ramPrime i : 𝓞 M) ∈ P)
    {z : 𝓞 M} (hz : z^2 = -(ramPrime j : 𝓞 M)) :
    Ideal.Quotient.mk P (z ^ ramPrime i) =
      Ideal.Quotient.mk P ((rowSign i j : 𝓞 M) * z) := by
  let A := 𝓞 M ⧸ P
  let q := Ideal.Quotient.mk P
  let k := ramPrime i / 2
  have hp0 : (ramPrime i : A) = 0 := by
    rw [← map_natCast q, Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  have hc : (-(ramPrime j : A))^k = (rowSign i j : A) := by
    obtain ⟨m, hm⟩ := row_residues i j hij
    have hc := congrArg (Int.castRingHom A) hm
    simp only [map_sub, map_pow, map_neg, map_natCast, map_mul, hp0, zero_mul, Int.coe_castRingHom] at hc
    exact sub_eq_zero.mp hc
  calc
    q (z ^ ramPrime i) = q (z ^ (2*k + 1)) := by rw [← ramPrime_odd i]
    _ = q ((z ^ 2)^k * z) := by rw [pow_succ, pow_mul]
    _ = q ((rowSign i j : 𝓞 M) * z) := by
      rw [hz, map_mul, map_pow, map_neg, map_natCast, hc, map_mul, map_intCast]

/-- An actual Frobenius lift has the prescribed signs on all other radicals. -/
lemma frobenius_other {i j : Fin 5} (hij : i ≠ j)
    {P : Ideal (𝓞 M)} [hP : P.IsMaximal] (hp : (ramPrime i : 𝓞 M) ∈ P)
    {σ : Gal(M/ℚ)} (hσ : IsArithFrobAt ℤ σ P) :
    σ (R.r j) = (rowSign i j : M) * R.r j := by
  have hover : P.LiesOver (Ideal.span {(ramPrime i : ℤ)}) := by
    apply (Ideal.liesOver_span_iff hP.ne_top (Nat.prime_iff_prime_int.mp (ramPrime_prime i))).mpr
    rwa [map_natCast]
  have hcard : Nat.card (ℤ ⧸ P.under ℤ) = ramPrime i := by
    rw [← P.over_def (Ideal.span {(ramPrime i : ℤ)}), ← Submodule.cardQuot_apply,
      ← Ideal.absNorm_apply, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]
  let z : 𝓞 M := ⟨R.r j, R.root_integral j⟩
  have hz : z^2 = -(ramPrime j : 𝓞 M) := by
    apply RingOfIntegers.ext
    simp only [map_pow, map_neg, map_natCast]
    exact R.sq j
  have h1 : (σ • z)^2 = -(ramPrime j : 𝓞 M) := by
    apply RingOfIntegers.ext
    simp only [map_pow, map_neg, map_natCast]
    change (σ (R.r j))^2 = _
    rw [← map_pow, R.sq, map_neg, map_natCast]
  have h2 : ((rowSign i j : 𝓞 M) * z)^2 = -(ramPrime j : 𝓞 M) := by
    rw [mul_pow, ← Int.cast_pow, rowSign_sq, Int.cast_one, one_mul, hz]
  have h3 : σ • z - (rowSign i j : 𝓞 M) * z ∈ P := by
    rw [← Ideal.Quotient.eq, ← residue_power hij hp hz, Ideal.Quotient.eq]
    rw [← hcard]
    exact hσ z
  have h := congrArg (algebraMap (𝓞 M) M) (root_eq_of_congruent hij hp h1 h2 h3)
  rw [map_mul, map_intCast] at h
  exact h

end Radicals
end Martinet
