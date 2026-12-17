module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.Abelianization.Defs

/-! # Sign coordinates of the abelianization -/

namespace Martinet

/-- If the five sign characters detect the five generating involutions
individually, they determine every element of the abelianization. -/
public theorem abelianization_signs {G : Type*} [Group G] (x : Fin 5 → G)
    (hx : ∀ i, x i ^ 2 = 1) (hgen : Subgroup.closure (Set.range x) = ⊤)
    (s : Fin 5 → G → Prop) [∀ i, DecidablePred (s i)]
    (h1 : ∀ i, ¬s i 1) (hm : ∀ i a b, s i (a * b) ↔ ¬(s i a ↔ s i b))
    (hs : ∀ i j, s i (x j) ↔ i = j) (g : G) :
    Abelianization.of g = ∏ i, if s i g then Abelianization.of (x i) else 1 := by
  let f (a : G) := ∏ i, if s i a then Abelianization.of (x i) else 1
  have hfm : ∀ a b, f (a * b) = f a * f b := by
    intro a b
    unfold f
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro i _
    have hi : Abelianization.of (x i) * Abelianization.of (x i) = 1 := by
      rw [← pow_two, ← map_pow, hx, map_one]
    by_cases ha : s i a <;> by_cases hb : s i b <;> simp [hm, ha, hb, hi]
  let F : G →* Abelianization G :=
    { toFun := f
      map_one' := by simp [f, h1]
      map_mul' := hfm }
  change Abelianization.of g = F g
  have hg : g ∈ Subgroup.closure (Set.range x) := hgen.symm ▸ Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨j, rfl⟩ := ha
    change Abelianization.of (x j) = f (x j)
    simp only [f, hs]
    exact (Fintype.prod_ite_eq' j (fun i => Abelianization.of (x i))).symm
  | one => rw [map_one, map_one]
  | mul a b _ _ ea eb => rw [map_mul, map_mul, ea, eb]
  | inv a _ ea => rw [map_inv, map_inv, ea]

end Martinet
