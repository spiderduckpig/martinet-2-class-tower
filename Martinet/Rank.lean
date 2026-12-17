module

public import Martinet.RankIdeal
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.GroupTheory.Index

@[expose] public section

/-!
# 2-rank four for the discriminant -766227

The classes killed by squaring are in bijection with the divisors of 7161.
The index of the squares follows by counting the fibers of the squaring map.
-/

open NumberField

namespace Martinet

variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

namespace Rank

lemma card_divisors : (7161 : ℕ).divisors.card = 16 := by
  rw [show 7161 = 3*7*11*31 by decide,
    Nat.Coprime.card_divisors_mul (by decide : (3*7*11 : ℕ).Coprime 31),
    Nat.Coprime.card_divisors_mul (by decide : (3*7 : ℕ).Coprime 11),
    Nat.Coprime.card_divisors_mul (by decide : (3 : ℕ).Coprime 7),
    Nat.Prime.divisors (by decide : Nat.Prime 3), Nat.Prime.divisors (by decide : Nat.Prime 7),
    Nat.Prime.divisors (by decide : Nat.Prime 11), Nat.Prime.divisors (by decide : Nat.Prime 31)]
  decide

/-- Parametrization of the 2-torsion, with one of the five primes omitted. -/
noncomputable def twoTorsionEquiv {w : 𝓞 K} (hw : (2*w-1)^2 = -766227) :
    ↥(7161 : ℕ).divisors ≃ ↥(powMonoidHom (α := ClassGroup (𝓞 K)) 2).ker := by
  let A := ↥(7161 : ℕ).divisors
  let B := ↥(powMonoidHom (α := ClassGroup (𝓞 K)) 2).ker
  have hA (a : A) : (a : ℕ) ∣ 7161 := Nat.dvd_of_mem_divisors a.prop
  have hB (b : B) : (b : ClassGroup (𝓞 K))^2 = 1 := b.prop
  have hex (a : A) : ∃ b : B, Rep (b : ClassGroup (𝓞 K)) (a : ℕ) := by
    obtain ⟨c,hc⟩ := rep_dvd hw ((hA a).trans (by decide))
    exact ⟨⟨c,hc.sq⟩, hc⟩
  let f : A → B := fun a => Classical.choose (hex a)
  have hf (a : A) : Rep (f a : ClassGroup (𝓞 K)) (a : ℕ) := Classical.choose_spec (hex a)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a a' he
    have h := hf a
    rw [he] at h
    exact Subtype.ext (small_unique hw (hA a) (hA a') h (hf a'))
  · intro b
    obtain ⟨m,hm,h⟩ := rep_small hw (hB b)
    let a : A := ⟨m,Nat.mem_divisors.mpr ⟨hm, by decide⟩⟩
    exact ⟨a,Subtype.ext ((hf a).unique h)⟩

end Rank

/-- The ideal class group of the quadratic field of discriminant -766227
has precisely sixteen elements killed by squaring. -/
theorem card_twoTorsion (hD : ∃ t : K, t^2 = -766227) :
    Nat.card (powMonoidHom (α := ClassGroup (𝓞 K)) 2).ker = 16 := by
  obtain ⟨w,hw⟩ := Rank.generator hD
  rw [← Nat.card_congr (Rank.twoTorsionEquiv hw), Nat.card_eq_fintype_card,
    Fintype.card_coe, Rank.card_divisors]

/-- The 2-rank is four, expressed as an index of 2⁴ for the subgroup of squares. -/
theorem card_classGroup_mod_squares (hD : ∃ t : K, t^2 = -766227) :
    Nat.card (ClassGroup (𝓞 K) ⧸ (powMonoidHom (α := ClassGroup (𝓞 K)) 2).range) = 16 := by
  rw [← Subgroup.index_eq_card, Subgroup.index_range, card_twoTorsion hD]

end Martinet
