module

public import Martinet.GroupTable

@[expose] public section

/-!
# The finite circulant criterion

Five generating involutions have a commuting lift in each prescribed pair
of abelianized coordinates. If the product of all five agrees with a further
involution in the abelianization, then a nilpotent group with these data has
derived length at most three.
-/

namespace Martinet

namespace Circulant

open scoped commutatorElement

variable {G : Type*} [Group G] {x : Fin 5 → G} {c u : G} {n : ℕ}

/-- The product of all five generators, starting at a given index. -/
def cycle (x : Fin 5 → G) (i : Fin 5) :=
  x i * x (i + 1) * x (i + 2) * x (i + 3) * x (i + 4)

theorem cycle_step (x : Fin 5 → G) (i : Fin 5) :
    q 0 (cycle x i) = q 0 (cycle x (i + 1)) := by
  unfold cycle
  rw [add11, add12, add13, add14]
  have h : x i * x (i + 1) * x (i + 2) * x (i + 3) * x (i + 4) =
      x i * (x (i + 1) * x (i + 2) * x (i + 3) * x (i + 4)) := by
    simp only [mul_assoc]
  rw [h, map_mul, (central (mem_zero (x i)) _).eq, ← map_mul]

theorem cycle_all (x : Fin 5 → G) (i : Fin 5) : q 0 (cycle x 0) = q 0 (cycle x i) := by
  have h₁ := cycle_step x 0
  have h₂ := h₁.trans (cycle_step x 1)
  have h₃ := h₂.trans (cycle_step x 2)
  have h₄ := h₃.trans (cycle_step x 3)
  rcases five_cases 0 i with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

theorem cycle_bracket (hc : q 0 c = q 0 (cycle x 0)) (i : Fin 5) (hu : u ∈ L G n) :
    q (n + 1) ⁅c, u⁆ =
      q (n + 1) ⁅x i, u⁆ * q (n + 1) ⁅x (i + 1), u⁆ * q (n + 1) ⁅x (i + 2), u⁆ *
        q (n + 1) ⁅x (i + 3), u⁆ * q (n + 1) ⁅x (i + 4), u⁆ := by
  rw [bracket_congr_left (hc.trans (cycle_all x i)) hu, cycle,
    bracket_mul_left _ _ hu, bracket_mul_left _ _ hu,
    bracket_mul_left _ _ hu, bracket_mul_left _ _ hu]

theorem Rows.c_a (hr : Rows x) (hc : q 0 c = q 0 (cycle x 0)) :
    q 3 ⁅c, a x⁆ = q 3 (a x ^ 2) := by
  rw [cycle_bracket hc 0 (a_mem x)]
  simp only [hr.action_a]
  have h := hr.exponent (hr.square_mem (a_mem x))
  rw [← pow_two, h, one_mul, ← pow_two, h, one_mul]

theorem Rows.c_b (hr : Rows x) (hc : q 0 c = q 0 (cycle x 0)) (i : Fin 5) :
    q 2 ⁅c, b x i⁆ = q 2 (b x i ^ 2 * a x) := by
  rw [cycle_bracket hc i (b_mem x i), hr.at_zero, hr.at_one, hr.at_two, hr.at_three, hr.at_four,
    mul_one, ← pow_two, hr.exponent (hr.square_mem (b_mem x i)), one_mul, map_mul]

/-- Squares of degree-three elements span degree four. -/
theorem Rows.square_onto (hr : Rows x) : Onto 2 3 (fun u : G => u ^ 2) := by
  refine hr.span.step hr.span_third (hr.square_map (by decide : 1 ≤ 2)).image ?_
  rintro _ ⟨j, rfl⟩ y hy
  rcases hy with rfl | ⟨i, rfl⟩
  · exact ⟨a x, a_mem x, hr.action_a j⟩
  · exact ⟨⁅x j, b x i⁆, bracket_mem _ (b_mem x i),
      bracket_square (x j) le_rfl (b_mem x i)⟩

/-- Bracketing with the distinguished involution also hits degree four. -/
theorem Rows.bracket_onto (hr : Rows x) (hc : q 0 c = q 0 (cycle x 0)) :
    Onto 2 3 (fun u : G => ⁅c, u⁆) := by
  have hp := (bracket_right_map 2 c).image
  have hq := (hr.square_map (by decide : 1 ≤ 2)).preimage hp
  intro v hv
  obtain ⟨w, hw, ew⟩ := hr.square_onto v hv
  refine hp.congr ew.symm (hr.span_third _ hq ?_ w hw)
  have ha : Hit 2 3 (fun u : G => ⁅c, u⁆) (a x ^ 2) :=
    ⟨a x, a_mem x, (hr.c_a hc).symm⟩
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact ha
  · have hba : Hit 2 3 (fun u : G => ⁅c, u⁆) ((b x i ^ 2 * a x) ^ 2) :=
      ⟨b x i ^ 2, hr.square_mem (b_mem x i),
        (hr.square_congr (hr.c_b hc i).symm).trans (bracket_square c le_rfl (b_mem x i)).symm⟩
    have h := hq.mul ((L G 2).mul_mem (hr.square_mem (b_mem x i)) (a_mem x))
      ((L G 2).inv_mem (a_mem x)) hba (hq.inv (a_mem x) ha)
    rwa [mul_inv_cancel_right] at h

end Circulant

open Circulant

/-- The nilpotent circulant criterion. No independence or order assumption
on the images in the abelianization is needed. -/
theorem circulant_of_nilpotent {G : Type*} [Group G] (hG : Group.IsNilpotent G)
    (x f : Fin 5 → G) (c : G) (hx : ∀ i, x i ^ 2 = 1)
    (hgen : Subgroup.closure (Set.range x) = ⊤)
    (hxf : ∀ i, Commute (x i) (f i))
    (hf : ∀ i, (f i)⁻¹ * (x (i + 1) * x (i + 2)) ∈ commutator G)
    (hc : c ^ 2 = 1)
    (hcm : c⁻¹ * (x 0 * x 1 * x 2 * x 3 * x 4) ∈ commutator G) :
    derivedSeries G 3 = ⊥ := by
  have hr := rows_of_commute ⟨hx, hgen⟩ f hxf hf
  have hmask : q 0 c = q 0 (cycle x 0) := q_eq.mpr hcm
  exact derived_of_abelian (hr.abelian_tail hG hc (by decide : 1 ≤ 2)
    hr.square_onto (hr.bracket_onto hmask))

/-- A finite 2-group satisfying the five circulant relations has derived
length at most three. -/
theorem circulant_derivedSeries_three {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (x f : Fin 5 → G) (c : G) (hx : ∀ i, x i ^ 2 = 1)
    (hgen : Subgroup.closure (Set.range x) = ⊤)
    (hxf : ∀ i, Commute (x i) (f i))
    (hf : ∀ i, (f i)⁻¹ * (x (i + 1) * x (i + 2)) ∈ commutator G)
    (hc : c ^ 2 = 1)
    (hcm : c⁻¹ * (x 0 * x 1 * x 2 * x 3 * x 4) ∈ commutator G) :
    derivedSeries G 3 = ⊥ :=
  circulant_of_nilpotent hG.isNilpotent x f c hx hgen hxf hf hc hcm

end Martinet
