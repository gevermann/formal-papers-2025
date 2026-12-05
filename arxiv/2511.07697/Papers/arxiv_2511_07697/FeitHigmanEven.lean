module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Petit, Geertrui Van de Voorde,
   "On certain blocking sets and the minimum weight of the code of generalised polygons",
   arXiv:2511.07697 (v1), https://arxiv.org/abs/2511.07697v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07697.FeitHigmanOdd
import Mathlib.NumberTheory.Niven
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Real.Irrational

/-!
# Even-Gonality Bose–Mesner Algebra and Feit–Higman Conditions

Bose–Mesner distance-algebra recurrence for `Configuration.pointDistMatrix` in even-gonality
thick generalised `(2 * m)`-gons (`evenPolyP`, `aeval_evenPolyP`), Christoffel–Darboux
eigenvalue projection traces (`evenCDPoly`), Niven rationality constraints (`niven_thick_even`),
and the quadrangle divisibility condition (`dvd_of_quadrangle_order`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_07697.evenPolyP`, `Papers.arxiv_2511_07697.evenCDPoly`
- `Papers.arxiv_2511_07697.aeval_evenPolyP`, `Papers.arxiv_2511_07697.niven_thick_even`
- `Papers.arxiv_2511_07697.dvd_of_quadrangle_order`

## Source correspondence

- `main.tex` (`arXiv:2511.07697v1`, Theorem 1, lines 139–149):
  even-gonality Feit–Higman divisibility and square conditions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration
open scoped Matrix


section EvenBoseMesner

variable {P L : Type*} [Membership P L]

private lemma ncard_inl_leviSphere_eq (p₀ : P) (j : ℕ) :
    {z : P | Sum.inl z ∈ leviSphere P L p₀ (2 * j)}.ncard =
      (leviSphere P L p₀ (2 * j)).ncard := by
  have himg : leviSphere P L p₀ (2 * j) =
      Sum.inl '' {z : P | Sum.inl z ∈ leviSphere P L p₀ (2 * j)} := by
    ext (z | l); · simp
    simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
    exact fun hl ↦ Nat.not_odd_iff_even.mpr ⟨j, two_mul j⟩ (odd_of_inr_mem_leviSphere hl)
  conv_rhs => rw [himg, Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma mul_pointDistMatrix_apply [Fintype P] (j : ℕ) (x y : P) :
    (pointCollinearityMatrix P L * pointDistMatrix P L j) x y =
      ({z : P | Sum.inl z ∈ leviSphere P L x 2 ∧
        Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard : ℝ) := by
  classical
  rw [Matrix.mul_apply, pointCollinearityMatrix_def]
  have hterm : ∀ z : P, pointDistMatrix P L 1 x z * pointDistMatrix P L j z y =
      if Sum.inl z ∈ leviSphere P L x 2 ∧ Sum.inl z ∈ leviSphere P L y (2 * j) then 1 else 0 := by
    intro z; split_ifs with h
    · rw [pointDistMatrix_apply_of_edist_eq (by simpa using mem_leviSphere_iff.mp h.1),
        pointDistMatrix_apply_of_edist_eq ((leviGraph P L).edist_comm.trans
          (mem_leviSphere_iff.mp h.2)), mul_one]
    · rcases not_and_or.mp h with h1 | h2
      · rw [pointDistMatrix_apply_of_edist_ne (by simpa [mem_leviSphere_iff] using h1), zero_mul]
      · rw [pointDistMatrix_apply_of_edist_ne (fun hed ↦ h2 (mem_leviSphere_iff.mpr
          ((leviGraph P L).edist_comm.trans hed))), mul_zero]
  simp_rw [hterm, Finset.sum_boole]; congr 1
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_ofFinset]; rfl

private lemma ncard_sigma_eq_mul {α β : Type*} [Finite α] [Finite β]
    (P₁ : α → Prop) (R : α → β → Prop) {c : ℕ} (h : ∀ a, P₁ a → {b : β | R a b}.ncard = c) :
    {q : α × β | P₁ q.1 ∧ R q.1 q.2}.ncard = {a : α | P₁ a}.ncard * c := by
  classical
  cases nonempty_fintype α; cases nonempty_fintype β
  let e : ↑{q : α × β | P₁ q.1 ∧ R q.1 q.2} ≃ Σ a : {a : α // P₁ a}, {b : β // R a.1 b} :=
    ⟨fun q ↦ ⟨⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩⟩,
     fun ab ↦ ⟨(ab.1.1, ab.2.1), ab.1.2, ab.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr e,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ a : {a : α // P₁ a}, Fintype.card {b : β // R a.1 b} = c := fun a ↦ by
    rw [← Nat.card_eq_fintype_card]; exact (Nat.card_coe_set_eq _).trans (h a.1 a.2)
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]; rfl

private lemma ncard_collinear_inter_eq_pairs [PartialLinear P L] (x : P) (Q : P → Prop) :
    {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Q z}.ncard =
      {q : L × P | x ∈ q.1 ∧ q.2 ∈ q.1 ∧ q.2 ≠ x ∧ Q q.2}.ncard := by
  classical
  have heq : ∀ z : P, (Sum.inl z ∈ leviSphere P L x 2 ∧ Q z) ↔
      (z ≠ x ∧ (∃ l : L, x ∈ l ∧ z ∈ l) ∧ Q z) := fun z ↦ by
    rw [mem_leviSphere_iff, edist_leviGraph_inl_inl_eq_two_iff, ne_comm, and_assoc]
  let e : ↑{z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Q z} ≃
      ↑{q : L × P | x ∈ q.1 ∧ q.2 ∈ q.1 ∧ q.2 ≠ x ∧ Q q.2} :=
    { toFun := fun ⟨z, hz⟩ ↦
        let hz' := (heq z).mp hz; let hl := Classical.choose_spec hz'.2.1
        ⟨(Classical.choose hz'.2.1, z), hl.1, hl.2, hz'.1, hz'.2.2⟩
      invFun := fun ⟨⟨l, z⟩, hxl, hzl, hzx, hQz⟩ ↦ ⟨z, (heq z).mpr ⟨hzx, ⟨l, hxl, hzl⟩, hQz⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨l, z⟩, hxl, hzl, hzx, hQz⟩ ↦ by
        have hz' : z ≠ x ∧ (∃ l' : L, x ∈ l' ∧ z ∈ l') ∧ Q z := ⟨hzx, ⟨l, hxl, hzl⟩, hQz⟩
        have hl := Classical.choose_spec hz'.2.1
        exact Subtype.ext (Prod.ext (PartialLinear.eq_of_ne_point hzx hl.2 hl.1 hzl hxl) rfl) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr e

private lemma ncard_collinear_via_lines {m s t : ℕ}
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {x y : P} {j c : ℕ} (P₁ : L → Prop)
    (honly : ∀ l z, x ∈ l → z ∈ l → z ≠ x → Sum.inl z ∈ leviSphere P L y (2 * j) → P₁ l)
    (hfib : ∀ l, x ∈ l → P₁ l →
      {z : P | z ∈ l ∧ z ≠ x ∧ Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard = c) :
    {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard =
      {l : L | x ∈ l ∧ P₁ l}.ncard * c := by
  have : Finite P :=
    HasPolygonOrder.finite_points (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have : Finite L :=
    HasPolygonOrder.finite_lines (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have _ : PartialLinear P L := IsGeneralizedPolygon.instPartialLinear (n := 2 * m)
  rw [ncard_collinear_inter_eq_pairs (L := L) x]
  have heq : {q : L × P | x ∈ q.1 ∧ q.2 ∈ q.1 ∧ q.2 ≠ x ∧
      Sum.inl q.2 ∈ leviSphere P L y (2 * j)} =
      {q : L × P | (x ∈ q.1 ∧ P₁ q.1) ∧
        (q.2 ∈ q.1 ∧ q.2 ≠ x ∧ Sum.inl q.2 ∈ leviSphere P L y (2 * j))} := by
    ext ⟨l, z⟩; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxl, hzl, hzx, hzy⟩ ↦ ⟨⟨hxl, honly l z hxl hzl hzx hzy⟩, hzl, hzx, hzy⟩,
      fun ⟨⟨hxl, _⟩, hzl, hzx, hzy⟩ ↦ ⟨hxl, hzl, hzx, hzy⟩⟩
  rw [heq]
  exact ncard_sigma_eq_mul (fun l : L ↦ x ∈ l ∧ P₁ l)
    (fun l z ↦ z ∈ l ∧ z ≠ x ∧ Sum.inl z ∈ leviSphere P L y (2 * j)) (fun l hl ↦ hfib l hl.1 hl.2)

private lemma sphere_ne_of_ne_rad {x y z : P} {r j : ℕ} (hrj : r ≠ j)
    (hx : Sum.inl x ∈ leviSphere P L y (2 * r)) (hz : Sum.inl z ∈ leviSphere P L y (2 * j)) :
    z ≠ x := fun hzx ↦ by
  subst hzx
  have := Nat.cast_injective ((mem_leviSphere_iff.mp hx).symm.trans (mem_leviSphere_iff.mp hz))
  omega

private lemma sphere_inter_ncard_of_lt {m s t : ℕ}
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {x y : P} {r j : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r + 1 = j) (hj : j < m)
    (hx : Sum.inl x ∈ leviSphere P L y (2 * r)) :
    {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard =
      s * t := by
  rw [ncard_collinear_via_lines (m := m) (s := s) (t := t) (c := s)
    (fun l ↦ Sum.inr l ∈ leviSphere P L y (2 * r + 1)) ?_ ?_,
    ncard_linesThrough_mem_leviSphere_add_one (m := m) (s := s) (t := t) hr₁ (by omega) hx,
    mul_comm]
  · intro l z hxl hzl _ hzy
    rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hx
        (leviGraph_adj_inl_inr.mpr hxl) with hl | hl
    · rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hl
          (leviGraph_adj_inr_inl.mpr hzl) with hz | hz <;>
      · have := Nat.cast_injective ((mem_leviSphere_iff.mp hz).symm.trans
          (mem_leviSphere_iff.mp hzy)); omega
    · exact hl
  · intro l _ hl
    have heq : {z : P | z ∈ l ∧ z ≠ x ∧ Sum.inl z ∈ leviSphere P L y (2 * j)} =
        {z : P | z ∈ l ∧ Sum.inl z ∈ leviSphere P L y (2 * r + 2)} := by
      ext z; simp only [Set.mem_ofPred_eq, show 2 * j = 2 * r + 2 by omega]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨h1, h2⟩ ↦
        ⟨h1, sphere_ne_of_ne_rad (j := r + 1) (by omega) hx h2, h2⟩⟩
    rw [heq]; exact ncard_pointsOn_mem_leviSphere_add_two (m := m) (s := s) (t := t) (by omega) hl

private lemma sphere_inter_ncard_of_eq {m s t : ℕ}
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {x y : P} {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < m) (hx : Sum.inl x ∈ leviSphere P L y (2 * j)) :
    {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard =
      s - 1 := by
  rw [ncard_collinear_via_lines (m := m) (s := s) (t := t) (c := s - 1)
    (fun l ↦ Sum.inr l ∈ leviSphere P L y (2 * j - 1)) ?_ ?_,
    ncard_linesThrough_mem_leviSphere_sub_one (m := m) hj₁ hj₂ hx, one_mul]
  · intro l z hxl hzl hzx hzy
    rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hx
        (leviGraph_adj_inl_inr.mpr hxl) with hl | hl
    · exact hl
    · obtain ⟨_, -, huniq⟩ := existsUnique_point_mem_leviSphere_even (m := m) hj₂ hl
      exact False.elim (hzx ((huniq z ⟨hzl, hzy⟩).trans (huniq x ⟨hxl, hx⟩).symm))
  · intro l hxl hl
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hl
    have htot := ncard_pointsOn_mem_leviSphere_add_two (m := m) (s := s) (t := t) (by omega) hl
    rw [show 2 * k + 2 = 2 * (k + 1) by omega] at htot
    let S : Set P := {z : P | z ∈ l ∧ Sum.inl z ∈ leviSphere P L y (2 * (k + 1))}
    have hrem : {z : P | z ∈ l ∧ z ≠ x ∧ Sum.inl z ∈ leviSphere P L y (2 * (k + 1))} = S \ {x} :=
      by ext z; simp [S, and_left_comm, and_comm]
    have hxS : x ∈ S := ⟨hxl, hx⟩
    rw [hrem, Set.ncard_sdiff_singleton_of_mem hxS, htot]

private lemma sphere_inter_ncard_of_antipodal_self {m s t : ℕ}
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {x y : P} (hx : Sum.inl x ∈ leviSphere P L y (2 * m)) :
    {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Sum.inl z ∈ leviSphere P L y (2 * m)}.ncard =
      (s - 1) * (t + 1) := by
  have hm : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have h1 := ncard_collinear_via_lines (P := P) (L := L) (m := m) (s := s) (t := t)
    (x := x) (y := y) (j := m) (c := s - 1) (fun _ : L ↦ True) (fun _ _ _ _ _ _ ↦ trivial)
    fun l hxl _ ↦ by
      have hl := inr_mem_leviSphere_two_mul_sub_one_of_inl_mem_leviSphere_two_mul (m := m) hx hxl
      obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hk_lt : k < m := by omega
      have h2m1 : 2 * m - 1 = 2 * k + 1 := by omega
      rw [h2m1] at hl
      have htot := ncard_pointsOn_mem_leviSphere_add_two (m := m) (s := s) (t := t) hk_lt hl
      have h2m : 2 * k + 2 = 2 * m := by omega
      rw [h2m] at htot
      let S : Set P := {z : P | z ∈ l ∧ Sum.inl z ∈ leviSphere P L y (2 * m)}
      have hrem : {z : P | z ∈ l ∧ z ≠ x ∧ Sum.inl z ∈ leviSphere P L y (2 * m)} = S \ {x} := by
        ext z; simp [S, and_left_comm, and_comm]
      have hxS : x ∈ S := ⟨hxl, hx⟩
      rw [hrem, Set.ncard_sdiff_singleton_of_mem hxS, htot]
  simpa [HasPolygonOrder.ncard_linesThrough (s := s) (t := t) x, mul_comm] using h1

private lemma sphere_inter_ncard_of_succ_lt {m s t : ℕ}
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {x y : P} {j : ℕ} (hj : j + 1 < m) (hx : Sum.inl x ∈ leviSphere P L y (2 * (j + 1))) :
    {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard = 1 := by
  rw [ncard_collinear_via_lines (m := m) (s := s) (t := t) (c := 1)
    (fun l ↦ Sum.inr l ∈ leviSphere P L y (2 * (j + 1) - 1)) ?_ ?_,
    ncard_linesThrough_mem_leviSphere_sub_one (m := m) (by omega) hj hx]
  · intro l z hxl hzl _ hzy
    rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hx
        (leviGraph_adj_inl_inr.mpr hxl) with hl | hl
    · exact hl
    · rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hl
          (leviGraph_adj_inr_inl.mpr hzl) with hz | hz <;>
      · have := Nat.cast_injective ((mem_leviSphere_iff.mp hz).symm.trans
          (mem_leviSphere_iff.mp hzy)); omega
  · intro l _ hl
    have heq : {z : P | z ∈ l ∧ z ≠ x ∧ Sum.inl z ∈ leviSphere P L y (2 * j)} =
        {z : P | z ∈ l ∧ Sum.inl z ∈ leviSphere P L y (2 * j)} := by
      ext z; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, sphere_ne_of_ne_rad (by omega) hx h2, h2⟩⟩
    rw [heq]; exact ncard_pointsOn_mem_leviSphere_even (m := m) (by omega)
      ((show 2 * (j + 1) - 1 = 2 * j + 1 by omega) ▸ hl)

private lemma sphere_inter_ncard_of_antipodal_prev {m s t : ℕ}
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {x y : P} {j : ℕ} (hj : j + 1 = m) (hx : Sum.inl x ∈ leviSphere P L y (2 * m)) :
    {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard =
      t + 1 := by
  have := ncard_collinear_via_lines (P := P) (L := L) (m := m) (s := s) (t := t)
    (x := x) (y := y) (j := j) (c := 1) (fun _ : L ↦ True) (fun _ _ _ _ _ _ ↦ trivial)
    fun l hxl _ ↦ by
      have heq : {z : P | z ∈ l ∧ z ≠ x ∧ Sum.inl z ∈ leviSphere P L y (2 * j)} =
          {z : P | z ∈ l ∧ Sum.inl z ∈ leviSphere P L y (2 * j)} := by
        ext z; simp only [Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, sphere_ne_of_ne_rad (by omega) hx h2, h2⟩⟩
      rw [heq]
      have hl := inr_mem_leviSphere_two_mul_sub_one_of_inl_mem_leviSphere_two_mul (m := m) hx hxl
      exact ncard_pointsOn_mem_leviSphere_even (m := m) (by omega)
        ((show 2 * m - 1 = 2 * j + 1 by omega) ▸ hl)
  simpa [HasPolygonOrder.ncard_linesThrough (s := s) (t := t) x] using this

private lemma sphere_inter_ncard_of_antipodal_lt {m s t : ℕ}
    [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {x y : P} (hm : 2 ≤ m) (hx : Sum.inl x ∈ leviSphere P L y (2 * (m - 1))) :
    {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Sum.inl z ∈ leviSphere P L y (2 * m)}.ncard =
      s * t := by
  rw [ncard_collinear_via_lines (m := m) (s := s) (t := t) (c := s)
    (fun l ↦ Sum.inr l ∈ leviSphere P L y (2 * m - 1)) ?_ ?_,
    show 2 * m - 1 = 2 * (m - 1) + 1 by omega,
    ncard_linesThrough_mem_leviSphere_add_one (m := m) (s := s) (t := t) (j := m - 1)
      (by omega) (by omega) hx, mul_comm]
  · intro l z hxl hzl _ hzy
    rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hx
        (leviGraph_adj_inl_inr.mpr hxl) with hl | hl
    · rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hl
          (leviGraph_adj_inr_inl.mpr hzl) with hz | hz <;>
      · have := Nat.cast_injective ((mem_leviSphere_iff.mp hz).symm.trans
          (mem_leviSphere_iff.mp hzy)); omega
    · rwa [show 2 * (m - 1) + 1 = 2 * m - 1 by omega] at hl
  · intro l _ hl
    have heq : {z : P | z ∈ l ∧ z ≠ x ∧ Sum.inl z ∈ leviSphere P L y (2 * m)} =
        {z : P | z ∈ l ∧ Sum.inl z ∈ leviSphere P L y (2 * (m - 1) + 2)} := by
      ext z; simp only [Set.mem_ofPred_eq, show 2 * (m - 1) + 2 = 2 * m by omega]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨h1, h2⟩ ↦
        ⟨h1, sphere_ne_of_ne_rad (j := m) (by omega) hx h2, h2⟩⟩
    rw [heq]
    have hl' : Sum.inr l ∈ leviSphere P L y (2 * (m - 1) + 1) := by
      rwa [show 2 * m - 1 = 2 * (m - 1) + 1 by omega] at hl
    exact ncard_pointsOn_mem_leviSphere_add_two (m := m) (s := s) (t := t) (j := m - 1)
      (by omega) hl'

private lemma sphere_inter_ncard_eq_zero_of_far {x y : P} {r j : ℕ}
    (hx : Sum.inl x ∈ leviSphere P L y (2 * r)) (hfar : ¬ (r + 1 = j ∨ r = j ∨ r = j + 1)) :
    {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧ Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard = 0 := by
  have hempty : {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧
      Sum.inl z ∈ leviSphere P L y (2 * j)} = ∅ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hzx, hzy⟩
    have h1 : 2 * r ≤ 2 * j + 2 := Nat.cast_le.mp <|
      (mem_leviSphere_iff.mp hx).symm.trans_le <| (leviGraph P L).edist_triangle.trans_eq <| by
        rw [mem_leviSphere_iff.mp hzy, (leviGraph P L).edist_comm, mem_leviSphere_iff.mp hzx]
        push_cast; rfl
    have h2 : 2 * j ≤ 2 * r + 2 := Nat.cast_le.mp <|
      (mem_leviSphere_iff.mp hzy).symm.trans_le <| (leviGraph P L).edist_triangle.trans_eq <| by
        rw [mem_leviSphere_iff.mp hx, mem_leviSphere_iff.mp hzx]; push_cast; rfl
    omega
  rw [hempty, Set.ncard_empty]

private lemma mul_pointDistMatrix_eq_three_term {m : ℕ} [Fintype P]
    [IsGeneralizedPolygon P L (2 * m)] {j : ℕ} (hj₁ : 1 ≤ j) {c₁ c₂ c₃ : ℝ}
    (hprev : ∀ x y : P, Sum.inl x ∈ leviSphere P L y (2 * (j - 1)) →
      ({z : P | Sum.inl z ∈ leviSphere P L x 2 ∧
        Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard : ℝ) = c₁)
    (heq : ∀ x y : P, Sum.inl x ∈ leviSphere P L y (2 * j) →
      ({z : P | Sum.inl z ∈ leviSphere P L x 2 ∧
        Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard : ℝ) = c₂)
    (hnext : ∀ x y : P, Sum.inl x ∈ leviSphere P L y (2 * (j + 1)) →
      ({z : P | Sum.inl z ∈ leviSphere P L x 2 ∧
        Sum.inl z ∈ leviSphere P L y (2 * j)}.ncard : ℝ) = c₃) :
    pointCollinearityMatrix P L * pointDistMatrix P L j =
      c₁ • pointDistMatrix P L (j - 1) + c₂ • pointDistMatrix P L j +
        c₃ • pointDistMatrix P L (j + 1) := by
  ext x y
  rw [mul_pointDistMatrix_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  obtain ⟨r, _, hxy⟩ := exists_mem_leviSphere_even_of_point (P := P) (L := L) (m := m) y x
  have hxy_ed : (leviGraph P L).edist (Sum.inl x) (Sum.inl y) = (2 * r : ℕ) := by
    rw [(leviGraph P L).edist_comm]; exact mem_leviSphere_iff.mp hxy
  have hne : ∀ k : ℕ, k ≠ r → pointDistMatrix P L k x y = 0 := fun k hkr ↦
    pointDistMatrix_apply_of_edist_ne fun h ↦ hkr (by
      have := Nat.cast_injective (hxy_ed.symm.trans h); omega)
  by_cases hr_prev : r + 1 = j
  · have hr_eq : r = j - 1 := by omega
    rw [pointDistMatrix_apply_of_edist_eq (hr_eq ▸ hxy_ed), hne j (by omega),
      hne (j + 1) (by omega), hprev x y (hr_eq ▸ hxy)]; ring
  · by_cases hr_eq : r = j
    · subst hr_eq
      rw [hne (r - 1) (by omega), pointDistMatrix_apply_of_edist_eq hxy_ed,
        hne (r + 1) (by omega), heq x y hxy]; ring
    · by_cases hr_succ : r = j + 1
      · subst hr_succ
        rw [hne (j - 1) (by omega), hne j (by omega), pointDistMatrix_apply_of_edist_eq hxy_ed,
          hnext x y hxy]; ring
      · rw [hne (j - 1) (by omega), hne j (by omega), hne (j + 1) (by omega),
          sphere_inter_ncard_eq_zero_of_far hxy (by omega)]; simp

private lemma mul_pointDistMatrix_one_eq [Fintype P] [DecidableEq P]
    {m s t : ℕ} [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] :
    pointCollinearityMatrix P L * pointCollinearityMatrix P L =
      (s * (t + 1) : ℝ) • 1 + (s - 1 : ℝ) • pointCollinearityMatrix P L +
        (if m = 2 then (t + 1 : ℝ) else 1) • pointDistMatrix P L 2 := by
  have hm : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hs : 2 ≤ s :=
    HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have h := mul_pointDistMatrix_eq_three_term (P := P) (L := L) (m := m) (j := 1) le_rfl
    (c₁ := (s * (t + 1) : ℝ)) (c₂ := (s - 1 : ℝ)) (c₃ := if m = 2 then (t + 1 : ℝ) else 1)
    (fun x y hx ↦ by
      rw [Nat.sub_self, Nat.mul_zero, leviSphere_zero, Set.mem_singleton_iff] at hx
      have hxy : x = y := Sum.inl.inj hx; subst hxy
      have hset : {z : P | Sum.inl z ∈ leviSphere P L x 2 ∧
          Sum.inl z ∈ leviSphere P L x (2 * 1)} =
          {z : P | Sum.inl z ∈ leviSphere P L x (2 * 1)} := by ext; simp
      rw [hset, ncard_inl_leviSphere_eq,
        ncard_leviSphere_even (m := m) (s := s) (t := t) x le_rfl (by omega)]
      push_cast; ring)
    (fun x y hx ↦ by
      rw [sphere_inter_ncard_of_eq (m := m) (s := s) (t := t) le_rfl (by omega) hx,
        Nat.cast_sub (by omega)]; push_cast; rfl)
    (fun x y hx ↦ by
      by_cases hm2 : m = 2
      · subst hm2
        rw [sphere_inter_ncard_of_antipodal_prev (m := 2) (s := s) (t := t) rfl hx,
          ite_eq_left rfl]
        push_cast; ring
      · rw [sphere_inter_ncard_of_succ_lt (m := m) (s := s) (t := t) (j := 1) (by omega) hx,
          ite_eq_right hm2]
        simp)
  simpa [pointCollinearityMatrix_def, pointDistMatrix_zero] using h

private lemma mul_pointDistMatrix_interior_step [Fintype P]
    {m s t j : ℕ} [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    (hj₁ : 2 ≤ j) (hj₂ : j < m) :
    pointCollinearityMatrix P L * pointDistMatrix P L j =
      (s * t : ℝ) • pointDistMatrix P L (j - 1) + (s - 1 : ℝ) • pointDistMatrix P L j +
        (if j + 1 = m then (t + 1 : ℝ) else 1) • pointDistMatrix P L (j + 1) := by
  have hs : 2 ≤ s :=
    HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  exact mul_pointDistMatrix_eq_three_term (P := P) (L := L) (m := m) (j := j)
    (by omega) (c₁ := (s * t : ℝ)) (c₂ := (s - 1 : ℝ))
    (c₃ := if j + 1 = m then (t + 1 : ℝ) else 1)
    (fun x y hx ↦ by
      rw [sphere_inter_ncard_of_lt (m := m) (s := s) (t := t) (r := j - 1)
        (by omega) (by omega) hj₂ hx]; push_cast; rfl)
    (fun x y hx ↦ by
      rw [sphere_inter_ncard_of_eq (m := m) (s := s) (t := t) (by omega) hj₂ hx,
        Nat.cast_sub (by omega)]; push_cast; rfl)
    (fun x y hx ↦ by
      by_cases hjm : j + 1 = m
      · rw [hjm] at hx
        rw [sphere_inter_ncard_of_antipodal_prev (m := m) (s := s) (t := t) hjm hx,
          ite_eq_left hjm]
        push_cast; rfl
      · rw [sphere_inter_ncard_of_succ_lt (m := m) (s := s) (t := t) (by omega) hx,
          ite_eq_right hjm]
        simp)

private lemma mul_pointDistMatrix_antipodal [Fintype P]
    {m s t : ℕ} [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] :
    pointCollinearityMatrix P L * pointDistMatrix P L m =
      (s * t : ℝ) • pointDistMatrix P L (m - 1) +
        ((s - 1 : ℝ) * (t + 1 : ℝ)) • pointDistMatrix P L m := by
  have hm : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hs : 2 ≤ s :=
    HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have h := mul_pointDistMatrix_eq_three_term (P := P) (L := L) (m := m) (j := m) (by omega)
    (c₁ := (s * t : ℝ)) (c₂ := (s - 1 : ℝ) * (t + 1 : ℝ)) (c₃ := 0)
    (fun x y hx ↦ by
      rw [sphere_inter_ncard_of_antipodal_lt (m := m) (s := s) (t := t) hm hx]
      push_cast; rfl)
    (fun x y hx ↦ by
      rw [sphere_inter_ncard_of_antipodal_self (m := m) (s := s) (t := t) hx,
        Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring)
    (fun x y hx ↦ by
      exfalso
      have hle : ((2 * (m + 1) : ℕ) : ℕ∞) ≤ (2 * m : ℕ) := by
        have h1 := mem_leviSphere_iff.mp hx
        have h2 := SimpleGraph.edist_le_ediam (G := leviGraph P L) (u := Sum.inl y) (v := Sum.inl x)
        have h3 := IsGeneralizedPolygon.ediam_leviGraph (P := P) (L := L) (n := 2 * m)
        exact h1.symm.trans_le (h2.trans h3.le)
      have := Nat.cast_le.mp hle; omega)
  simpa using h

/-- Distance-algebra recurrence polynomials `P_j(X)` for even-gonality thick polygons:
`P_j(A) = A^{(j)}` for `j < m` and `P_m(A) = (t + 1) A^{(m)}`. -/
@[expose] noncomputable def evenPolyP (s t : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | j + 2 => if j = 0 then Polynomial.X ^ 2 - Polynomial.C (s - 1) * Polynomial.X -
               Polynomial.C (s * (t + 1))
             else (Polynomial.X - Polynomial.C (s - 1)) * evenPolyP s t (j + 1) -
               Polynomial.C (s * t) * evenPolyP s t j

/-- Base case `evenPolyP s t 0 = 1`. -/
lemma evenPolyP_zero (s t : ℝ) : evenPolyP s t 0 = 1 := rfl
/-- Base case `evenPolyP s t 1 = X`. -/
lemma evenPolyP_one (s t : ℝ) : evenPolyP s t 1 = Polynomial.X := rfl
/-- Quadratic case `evenPolyP s t 2 = X^2 - (s - 1) X - s(t + 1)`. -/
lemma evenPolyP_two (s t : ℝ) :
    evenPolyP s t 2 =
      Polynomial.X ^ 2 - Polynomial.C (s - 1) * Polynomial.X - Polynomial.C (s * (t + 1)) := by
  simp [evenPolyP]

/-- Three-term recurrence for `evenPolyP s t (j + 2)` when `1 ≤ j`. -/
lemma evenPolyP_succ_succ (s t : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    evenPolyP s t (j + 2) =
      (Polynomial.X - Polynomial.C (s - 1)) * evenPolyP s t (j + 1) -
        Polynomial.C (s * t) * evenPolyP s t j := by
  have hj0 : j ≠ 0 := by omega
  simp [evenPolyP, hj0]

private lemma evenPolyP_eq_chebU (s t : ℝ) : ∀ j : ℕ, 2 ≤ j →
    evenPolyP s t j =
      chebU (s - 1) (s * t) j + Polynomial.C (s - 1) * chebU (s - 1) (s * t) (j - 1) -
        Polynomial.C s * chebU (s - 1) (s * t) (j - 2)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    rw [evenPolyP_two, Nat.sub_self, show (2 - 1 : ℕ) = 1 by rfl,
      chebU_succ_succ (s - 1) (s * t) 0, chebU_one, chebU_zero]
    simp only [map_sub, map_add, map_mul, map_one]; ring
  | 3, _ => by
    rw [evenPolyP_succ_succ s t (by omega), evenPolyP_two, evenPolyP_one]
    simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl,
      chebU_succ_succ (s - 1) (s * t) 1, chebU_succ_succ (s - 1) (s * t) 0,
      chebU_one, chebU_zero]
    simp only [map_sub, map_add, map_mul, map_one]
    rw [chebU_one]; simp only [map_sub, map_one]; ring
  | j + 4, _ => by
    have ih1 := evenPolyP_eq_chebU s t (j + 2) (by omega)
    have ih2 := evenPolyP_eq_chebU s t (j + 3) (by omega)
    rw [evenPolyP_succ_succ s t (by omega), ih1, ih2]
    simp only [show j + 4 - 1 = j + 3 by omega, show j + 4 - 2 = j + 2 by omega,
      show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega,
      show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]
    rw [chebU_succ_succ (s - 1) (s * t) (j + 2), chebU_succ_succ (s - 1) (s * t) (j + 1),
      chebU_succ_succ (s - 1) (s * t) j]
    ring

private lemma evenPolyP_ann_identity (s t : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    (Polynomial.X - Polynomial.C ((s - 1) * (t + 1))) * evenPolyP s t m -
        Polynomial.C (s * t * (t + 1)) * evenPolyP s t (m - 1) =
      (Polynomial.X - Polynomial.C (s * (t + 1))) * (Polynomial.X + Polynomial.C (t + 1)) *
        chebU (s - 1) (s * t) (m - 1) := by
  by_cases hm2 : m = 2
  · subst hm2
    rw [evenPolyP_two, evenPolyP_one, show (2 - 1 : ℕ) = 1 by rfl, chebU_one]
    simp only [map_mul, map_sub, map_add, map_one]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    rw [evenPolyP_eq_chebU s t (k + 3) (by omega),
      evenPolyP_eq_chebU s t (k + 3 - 1) (by omega)]
    simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
      show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    let Y := Polynomial.X - Polynomial.C (s - 1)
    have hU2 : chebU (s - 1) (s * t) (k + 2) =
        Y * chebU (s - 1) (s * t) (k + 1) - Polynomial.C (s * t) * chebU (s - 1) (s * t) k := rfl
    have hU3 : chebU (s - 1) (s * t) (k + 3) =
        Y * (Y * chebU (s - 1) (s * t) (k + 1) -
          Polynomial.C (s * t) * chebU (s - 1) (s * t) k) -
          Polynomial.C (s * t) * chebU (s - 1) (s * t) (k + 1) := by
      rw [chebU_succ_succ (s - 1) (s * t) (k + 1), hU2]
    have hX : Polynomial.X = Y + Polynomial.C (s - 1) := by dsimp [Y]; ring
    rw [hX, hU3, hU2]
    simp only [map_mul, map_sub, map_add, map_one]
    ring

/-- Polynomial evaluation of `evenPolyP` on `pointCollinearityMatrix P L` and annihilation
identity. -/
lemma aeval_evenPolyP [Fintype P] [DecidableEq P]
    {m s t : ℕ} [hG : IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] :
    (∀ j, j < m →
      Polynomial.aeval (R := ℝ) (pointCollinearityMatrix P L) (evenPolyP s t j) =
        pointDistMatrix P L j) ∧
    Polynomial.aeval (R := ℝ) (pointCollinearityMatrix P L) (evenPolyP s t m) =
      (t + 1 : ℝ) • pointDistMatrix P L m ∧
    Polynomial.aeval (R := ℝ) (pointCollinearityMatrix P L)
      ((Polynomial.X - Polynomial.C ((s : ℝ) * (t + 1))) *
        (Polynomial.X + Polynomial.C ((t : ℝ) + 1)) *
        chebU (s - 1 : ℝ) (s * t : ℝ) (m - 1)) = 0 := by
  have hm : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hlt : ∀ j, j < m →
      Polynomial.aeval (R := ℝ) (pointCollinearityMatrix P L) (evenPolyP s t j) =
        pointDistMatrix P L j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjm
      match j with
      | 0 => simp [evenPolyP_zero, pointDistMatrix_zero]
      | 1 => simp [evenPolyP_one, pointCollinearityMatrix_def]
      | 2 =>
        rw [evenPolyP_two, map_sub, map_sub, map_pow, map_mul, Polynomial.aeval_X,
          aeval_C_smul, aeval_C_smul, smul_mul_assoc, one_mul]
        have hmul := mul_pointDistMatrix_one_eq (P := P) (L := L) (m := m) (s := s) (t := t)
        rw [ite_eq_right (by omega : m ≠ 2), one_smul] at hmul
        rw [sq, hmul]; abel
      | k + 3 =>
        rw [evenPolyP_succ_succ s t (by omega), map_sub, map_mul, map_mul, map_sub,
          Polynomial.aeval_X, aeval_C_smul, aeval_C_smul, smul_mul_assoc, one_mul,
          ih (k + 2) (by omega) (by omega), ih (k + 1) (by omega) (by omega)]
        have hmul := mul_pointDistMatrix_interior_step (P := P) (L := L) (m := m) (s := s) (t := t)
          (j := k + 2) (by omega) (by omega)
        rw [ite_eq_right (by omega : k + 2 + 1 ≠ m),
          one_smul, show k + 2 - 1 = k + 1 by omega] at hmul
        rw [sub_mul, smul_mul_assoc, one_mul, hmul]; abel
  have hPm : Polynomial.aeval (R := ℝ) (pointCollinearityMatrix P L) (evenPolyP s t m) =
      (t + 1 : ℝ) • pointDistMatrix P L m := by
    by_cases hm2 : m = 2
    · subst hm2
      rw [evenPolyP_two, map_sub, map_sub, map_pow, map_mul, Polynomial.aeval_X,
        aeval_C_smul, aeval_C_smul, smul_mul_assoc, one_mul]
      have hmul := mul_pointDistMatrix_one_eq (P := P) (L := L) (m := 2) (s := s) (t := t)
      rw [ite_eq_left rfl] at hmul
      rw [sq, hmul]; abel
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      rw [evenPolyP_succ_succ s t (by omega), map_sub, map_mul, map_mul, map_sub,
        Polynomial.aeval_X, aeval_C_smul, aeval_C_smul, smul_mul_assoc, one_mul,
        hlt (k + 2) (by omega), hlt (k + 1) (by omega)]
      have hmul := mul_pointDistMatrix_interior_step (P := P) (L := L) (m := k + 3) (s := s)
        (t := t) (j := k + 2) (by omega) (by omega)
      rw [ite_eq_left rfl, show k + 2 - 1 = k + 1 by omega,
        show k + 2 + 1 = k + 3 by omega] at hmul
      rw [sub_mul, smul_mul_assoc, one_mul, hmul]; abel
  have hann : Polynomial.aeval (R := ℝ) (pointCollinearityMatrix P L)
      ((Polynomial.X - Polynomial.C ((s : ℝ) * (t + 1))) *
        (Polynomial.X + Polynomial.C ((t : ℝ) + 1)) *
        chebU (s - 1 : ℝ) (s * t : ℝ) (m - 1)) = 0 := by
    rw [← evenPolyP_ann_identity s t hm]
    simp only [map_sub, map_mul, Polynomial.aeval_X, aeval_C_smul, smul_mul_assoc, one_mul,
      hPm, hlt (m - 1) (by omega)]
    rw [sub_mul, mul_smul_comm]
    have hmul := mul_pointDistMatrix_antipodal (P := P) (L := L) (m := m) (s := s) (t := t)
    rw [hmul, smul_add, smul_smul, smul_smul]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hs1 : ((s : ℝ) • (1 : Matrix P P ℝ) - (1 : ℝ) • (1 : Matrix P P ℝ)) =
        ((s : ℝ) - 1) • (1 : Matrix P P ℝ) := (sub_smul _ _ _).symm
    rw [hs1, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, smul_smul]
    have h1 : ((t : ℝ) + 1) * ((s : ℝ) * t) = (s : ℝ) * (t : ℝ) * ((t : ℝ) + 1) := by ring
    have h2 : ((t : ℝ) + 1) * (((s : ℝ) - 1) * ((t : ℝ) + 1)) =
        ((t : ℝ) + 1) * ((t : ℝ) + 1) * ((s : ℝ) - 1) := by ring
    have h3 : (s : ℝ) * ((t : ℝ) * ((t : ℝ) + 1)) = (s : ℝ) * (t : ℝ) * ((t : ℝ) + 1) := by ring
    rw [h1, h2, h3]
    abel
  exact ⟨hlt, hPm, hann⟩

/-- Point-distance sphere valency `k_j` for a generalized polygon of order `(s, t)` (`j < m`). -/
@[expose] noncomputable def evenKDeg (s t : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else s ^ j * (t + 1) * t ^ (j - 1)

/-- Definitional unfolding for `evenKDeg` at `j = 0`. -/
@[simp] lemma evenKDeg_zero (s t : ℝ) : evenKDeg s t 0 = 1 := rfl

/-- Definitional unfolding for `evenKDeg` when `j ≠ 0`. -/
lemma evenKDeg_of_ne_zero (s t : ℝ) {j : ℕ} (hj : j ≠ 0) :
    evenKDeg s t j = s ^ j * (t + 1) * t ^ (j - 1) := ite_eq_right hj

/-- Christoffel–Darboux spectral projector polynomial at eigenvalue `r` for even `n = 2m`. -/
@[expose] noncomputable def evenCDPoly (s t : ℝ) (m : ℕ) (r : ℝ) : Polynomial ℝ :=
  (∑ j ∈ Finset.range m,
      Polynomial.C ((evenPolyP s t j).eval r / evenKDeg s t j) * evenPolyP s t j) +
    Polynomial.C ((evenPolyP s t m).eval r / (s ^ m * t ^ (m - 1) * (t + 1) ^ 2)) *
      evenPolyP s t m

/-- Definitional unfolding of `evenCDPoly`. -/
lemma evenCDPoly_def (s t : ℝ) (m : ℕ) (r : ℝ) :
    evenCDPoly s t m r =
      (∑ j ∈ Finset.range m,
          Polynomial.C ((evenPolyP s t j).eval r / evenKDeg s t j) * evenPolyP s t j) +
        Polynomial.C ((evenPolyP s t m).eval r / (s ^ m * t ^ (m - 1) * (t + 1) ^ 2)) *
          evenPolyP s t m := rfl

private lemma evenCDPoly_partial_identity (s t r : ℝ) (hs0 : s ≠ 0) (ht0 : t ≠ 0)
    (ht1 : t + 1 ≠ 0) :
    ∀ M : ℕ, 1 ≤ M →
      (Polynomial.X - Polynomial.C r) *
          (∑ j ∈ Finset.range (M + 1),
            Polynomial.C ((evenPolyP s t j).eval r / evenKDeg s t j) * evenPolyP s t j) =
        Polynomial.C (1 / (s ^ M * (t + 1) * t ^ (M - 1))) *
          (Polynomial.C ((evenPolyP s t M).eval r) * evenPolyP s t (M + 1) -
            Polynomial.C ((evenPolyP s t (M + 1)).eval r) * evenPolyP s t M)
  | 0, h => by omega
  | 1, _ => by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [evenKDeg, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, Nat.sub_self, pow_zero, pow_one,
      mul_one, evenPolyP_zero, evenPolyP_one, Polynomial.eval_one, Polynomial.eval_X, map_one,
      div_one]
    have hst : s * (t + 1) ≠ 0 := mul_ne_zero hs0 ht1
    rw [show Polynomial.C (r / (s * (t + 1))) =
        Polynomial.C (s * (t + 1))⁻¹ * Polynomial.C r from by
      rw [← map_mul, inv_mul_eq_div]]
    have hinv : Polynomial.C ((s * (t + 1))⁻¹) * Polynomial.C (s * (t + 1)) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hst, map_one]
    have h1 : (Polynomial.X - Polynomial.C r) * 1 +
          (Polynomial.X - Polynomial.C r) *
            (Polynomial.C (s * (t + 1))⁻¹ * Polynomial.C r * Polynomial.X) =
        Polynomial.C (s * (t + 1))⁻¹ *
          ((Polynomial.X - Polynomial.C r) * Polynomial.C (s * (t + 1)) +
            (Polynomial.X - Polynomial.C r) * (Polynomial.C r * Polynomial.X)) := by
      calc (Polynomial.X - Polynomial.C r) * 1 +
              (Polynomial.X - Polynomial.C r) *
                (Polynomial.C (s * (t + 1))⁻¹ * Polynomial.C r * Polynomial.X)
          = (Polynomial.X - Polynomial.C r) *
                (Polynomial.C (s * (t + 1))⁻¹ * Polynomial.C (s * (t + 1))) +
              Polynomial.C (s * (t + 1))⁻¹ *
                ((Polynomial.X - Polynomial.C r) * (Polynomial.C r * Polynomial.X)) := by
            rw [hinv]; ring
        _ = _ := by ring
    rw [mul_add, h1, ← one_div (s * (t + 1))]
    congr 1
    rw [evenPolyP_two, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C]
    simp only [map_sub, map_pow, map_mul, map_add, map_one]; ring
  | M + 2, _ => by
    have ih := evenCDPoly_partial_identity s t r hs0 ht0 ht1 (M + 1) (by omega)
    rw [Finset.sum_range_succ, mul_add, ih]
    have hX : Polynomial.X * evenPolyP s t (M + 2) =
        evenPolyP s t (M + 3) + Polynomial.C (s - 1) * evenPolyP s t (M + 2) +
          Polynomial.C (s * t) * evenPolyP s t (M + 1) := by
      rw [evenPolyP_succ_succ s t (j := M + 1) (by omega)]; ring
    have hr : r * (evenPolyP s t (M + 2)).eval r =
        (evenPolyP s t (M + 3)).eval r + (s - 1) * (evenPolyP s t (M + 2)).eval r +
          s * t * (evenPolyP s t (M + 1)).eval r := by
      have h := congrArg (Polynomial.eval r) (evenPolyP_succ_succ s t (j := M + 1) (by omega))
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C] at h
      linarith
    have hC_hr : Polynomial.C r * Polynomial.C ((evenPolyP s t (M + 2)).eval r) =
        Polynomial.C ((evenPolyP s t (M + 3)).eval r) +
          Polynomial.C (s - 1) * Polynomial.C ((evenPolyP s t (M + 2)).eval r) +
          Polynomial.C (s * t) * Polynomial.C ((evenPolyP s t (M + 1)).eval r) := by
      rw [← map_mul, hr, map_add, map_add, map_mul, map_mul]
    set c₀ := 1 / (s ^ (M + 1) * (t + 1) * t ^ M)
    set c₁ := 1 / (s ^ (M + 2) * (t + 1) * t ^ (M + 1))
    have hc_rel : c₁ * (s * t) = c₀ := by
      dsimp [c₀, c₁]
      rw [pow_succ s (M + 1), pow_succ t M]
      field_simp [hs0, ht0, ht1]
    have hCc_rel : Polynomial.C c₁ * Polynomial.C (s * t) = Polynomial.C c₀ := by
      rw [← map_mul, hc_rel]
    have hterm : (Polynomial.X - Polynomial.C r) *
          (Polynomial.C ((evenPolyP s t (M + 2)).eval r / evenKDeg s t (M + 2)) *
            evenPolyP s t (M + 2)) =
        Polynomial.C c₁ *
          (Polynomial.C ((evenPolyP s t (M + 2)).eval r) * evenPolyP s t (M + 3) -
            Polynomial.C ((evenPolyP s t (M + 3)).eval r) * evenPolyP s t (M + 2)) -
        Polynomial.C c₀ *
          (Polynomial.C ((evenPolyP s t (M + 1)).eval r) * evenPolyP s t (M + 2) -
            Polynomial.C ((evenPolyP s t (M + 2)).eval r) * evenPolyP s t (M + 1)) := by
      simp only [evenKDeg, show M + 2 ≠ 0 by omega, ↓reduceIte, show M + 2 - 1 = M + 1 by omega]
      rw [show (evenPolyP s t (M + 2)).eval r / (s ^ (M + 2) * (t + 1) * t ^ (M + 1)) =
          c₁ * (evenPolyP s t (M + 2)).eval r by dsimp [c₁]; ring, map_mul]
      calc (Polynomial.X - Polynomial.C r) *
              (Polynomial.C c₁ * Polynomial.C ((evenPolyP s t (M + 2)).eval r) *
                evenPolyP s t (M + 2))
          = Polynomial.C c₁ * (Polynomial.C ((evenPolyP s t (M + 2)).eval r) *
              (Polynomial.X * evenPolyP s t (M + 2)) -
              (Polynomial.C r * Polynomial.C ((evenPolyP s t (M + 2)).eval r)) *
                evenPolyP s t (M + 2)) := by ring
        _ = Polynomial.C c₁ * (Polynomial.C ((evenPolyP s t (M + 2)).eval r) *
              (evenPolyP s t (M + 3) + Polynomial.C (s - 1) * evenPolyP s t (M + 2) +
                Polynomial.C (s * t) * evenPolyP s t (M + 1)) -
              (Polynomial.C ((evenPolyP s t (M + 3)).eval r) +
                Polynomial.C (s - 1) * Polynomial.C ((evenPolyP s t (M + 2)).eval r) +
                Polynomial.C (s * t) * Polynomial.C ((evenPolyP s t (M + 1)).eval r)) *
                evenPolyP s t (M + 2)) := by rw [hX, hC_hr]
        _ = Polynomial.C c₁ * (Polynomial.C ((evenPolyP s t (M + 2)).eval r) *
                evenPolyP s t (M + 3) -
              Polynomial.C ((evenPolyP s t (M + 3)).eval r) * evenPolyP s t (M + 2)) -
            (Polynomial.C c₁ * Polynomial.C (s * t)) *
              (Polynomial.C ((evenPolyP s t (M + 1)).eval r) * evenPolyP s t (M + 2) -
                Polynomial.C ((evenPolyP s t (M + 2)).eval r) * evenPolyP s t (M + 1)) := by
            ring
        _ = _ := by rw [hCc_rel]
    rw [hterm, show M + 1 - 1 = M by omega, show M + 2 - 1 = M + 1 by omega]
    dsimp only [c₀, c₁]; ring

/-- Christoffel–Darboux annihilation factorization `(X - r) * evenCDPoly s t m r`. -/
lemma evenCDPoly_christoffelDarboux {s t : ℝ} (hs0 : s ≠ 0) (ht0 : t ≠ 0)
    (ht1 : t + 1 ≠ 0) {m : ℕ} (hm : 2 ≤ m) {r : ℝ}
    (hroot : ((Polynomial.X - Polynomial.C (s * (t + 1))) *
      (Polynomial.X + Polynomial.C (t + 1)) * chebU (s - 1) (s * t) (m - 1)).eval r = 0) :
    (Polynomial.X - Polynomial.C r) * evenCDPoly s t m r =
      Polynomial.C ((evenPolyP s t m).eval r / (s ^ m * t ^ (m - 1) * (t + 1) ^ 2)) *
        ((Polynomial.X - Polynomial.C (s * (t + 1))) * (Polynomial.X + Polynomial.C (t + 1)) *
          chebU (s - 1) (s * t) (m - 1)) := by
  have hpart := evenCDPoly_partial_identity s t r hs0 ht0 ht1 (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega, show m - 1 - 1 = m - 2 by omega] at hpart
  have hCD : (Polynomial.X - Polynomial.C r) * evenCDPoly s t m r =
      Polynomial.C ((evenPolyP s t m).eval r / (s ^ m * t ^ (m - 1) * (t + 1) ^ 2)) *
        ((Polynomial.X - Polynomial.C ((s - 1) * (t + 1))) * evenPolyP s t m -
          Polynomial.C (s * t * (t + 1)) * evenPolyP s t (m - 1)) := by
    rw [evenCDPoly, mul_add, hpart]
    have hann_r : (r - (s - 1) * (t + 1)) * (evenPolyP s t m).eval r =
        s * t * (t + 1) * (evenPolyP s t (m - 1)).eval r := by
      have h := congrArg (Polynomial.eval r) (evenPolyP_ann_identity s t hm)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, hroot] at h
      linarith
    have hCr : Polynomial.C r * Polynomial.C ((evenPolyP s t m).eval r) =
        Polynomial.C ((s - 1) * (t + 1)) * Polynomial.C ((evenPolyP s t m).eval r) +
          Polynomial.C (s * t * (t + 1)) * Polynomial.C ((evenPolyP s t (m - 1)).eval r) := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_add]
      congr 1; linarith
    set a := 1 / (s ^ m * t ^ (m - 1) * (t + 1) ^ 2)
    have ha_rel : a * (s * t * (t + 1)) = 1 / (s ^ (m - 1) * (t + 1) * t ^ (m - 2)) := by
      dsimp [a]
      rw [show s ^ m = s ^ (m - 1) * s by rw [← pow_succ, show m - 1 + 1 = m by omega],
        show t ^ (m - 1) = t ^ (m - 2) * t by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]]
      field_simp [hs0, ht0, ht1]
    have hCa_rel : Polynomial.C a * Polynomial.C (s * t * (t + 1)) =
        Polynomial.C (1 / (s ^ (m - 1) * (t + 1) * t ^ (m - 2))) := by rw [← map_mul, ha_rel]
    rw [show (evenPolyP s t m).eval r / (s ^ m * t ^ (m - 1) * (t + 1) ^ 2) =
        a * (evenPolyP s t m).eval r by dsimp [a]; ring, map_mul, ← hCa_rel]
    calc (Polynomial.C a * Polynomial.C (s * t * (t + 1))) *
            (Polynomial.C ((evenPolyP s t (m - 1)).eval r) * evenPolyP s t m -
              Polynomial.C ((evenPolyP s t m).eval r) * evenPolyP s t (m - 1)) +
          (Polynomial.X - Polynomial.C r) *
            (Polynomial.C a * Polynomial.C ((evenPolyP s t m).eval r) * evenPolyP s t m)
        = (Polynomial.C a * Polynomial.C (s * t * (t + 1))) *
            (Polynomial.C ((evenPolyP s t (m - 1)).eval r) * evenPolyP s t m -
              Polynomial.C ((evenPolyP s t m).eval r) * evenPolyP s t (m - 1)) +
          Polynomial.C a *
            (Polynomial.C ((evenPolyP s t m).eval r) * (Polynomial.X * evenPolyP s t m) -
              (Polynomial.C r * Polynomial.C ((evenPolyP s t m).eval r)) * evenPolyP s t m) := by
            ring
      _ = (Polynomial.C a * Polynomial.C (s * t * (t + 1))) *
            (Polynomial.C ((evenPolyP s t (m - 1)).eval r) * evenPolyP s t m -
              Polynomial.C ((evenPolyP s t m).eval r) * evenPolyP s t (m - 1)) +
          Polynomial.C a *
            (Polynomial.C ((evenPolyP s t m).eval r) * (Polynomial.X * evenPolyP s t m) -
              (Polynomial.C ((s - 1) * (t + 1)) * Polynomial.C ((evenPolyP s t m).eval r) +
                Polynomial.C (s * t * (t + 1)) * Polynomial.C ((evenPolyP s t (m - 1)).eval r)) *
                evenPolyP s t m) := by rw [hCr]
      _ = _ := by ring
  rwa [evenPolyP_ann_identity s t hm] at hCD

/-- Exact value `(evenCDPoly s t m r).eval r` at any root `r` of `chebU (s - 1) (s * t) (m - 1)`. -/
lemma evenCDPoly_eval_cheb_root {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hroot : (chebU (s - 1) (s * t) (m - 1)).eval r = 0)
    (hr_ne : (r - (s - 1)) ^ 2 - 4 * (s * t) ≠ 0) :
    (evenCDPoly s t m r).eval r =
      2 * (m : ℝ) * ((s * (t + 1) - r) * (r + t + 1)) /
        ((t + 1) * (4 * (s * t) - (r - (s - 1)) ^ 2)) := by
  have hroot_ann : ((Polynomial.X - Polynomial.C (s * (t + 1))) *
      (Polynomial.X + Polynomial.C (t + 1)) * chebU (s - 1) (s * t) (m - 1)).eval r = 0 := by
    simp [hroot]
  have hCD := evenCDPoly_christoffelDarboux hs0.ne' ht0.ne' (by linarith) hm hroot_ann
  have hderiv := congrArg Polynomial.derivative hCD
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add] at hderiv
  have heval := congrArg (Polynomial.eval r) hderiv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero] at heval
  rw [Polynomial.derivative_mul] at heval
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, hroot, mul_zero, zero_add] at heval
  have hUd := congrArg (Polynomial.eval r) (chebU_deriv_id (s - 1) (s * t) (m - 1))
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, hroot, mul_zero, sub_zero] at hUd
  have hUm : (chebU (s - 1) (s * t) m).eval r =
      -(s * t) * (chebU (s - 1) (s * t) (m - 2)).eval r := by
    have h := congrArg (Polynomial.eval r) (chebU_succ_succ (s - 1) (s * t) (m - 2))
    rw [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] at h
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      hroot, mul_zero, zero_sub] at h
    linarith
  have hPm_val : (evenPolyP s t m).eval r =
      -s * (t + 1) * (chebU (s - 1) (s * t) (m - 2)).eval r := by
    have h := congrArg (Polynomial.eval r) (evenPolyP_eq_chebU s t m hm)
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      hroot, mul_zero, add_zero] at h
    rw [h, hUm]; ring
  have hcas : s * t * (chebU (s - 1) (s * t) (m - 2)).eval r ^ 2 = (s * t) ^ (m - 1) := by
    have h := congrArg (Polynomial.eval r) (chebU_cassini (s - 1) (s * t) (m - 2))
    rw [show m - 2 + 1 = m - 1 by omega, show m - 2 + 2 = m by omega] at h
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      hroot, sq, mul_zero, zero_sub, hUm] at h
    linarith
  have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hidx : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
  have hF_mul : (evenCDPoly s t m r).eval r * ((r - (s - 1)) ^ 2 - 4 * (s * t)) =
      ((evenPolyP s t m).eval r / (s ^ m * t ^ (m - 1) * (t + 1) ^ 2)) *
        ((r - s * (t + 1)) * (r + (t + 1)) *
          (((r - (s - 1)) ^ 2 - 4 * (s * t)) *
            (Polynomial.derivative (chebU (s - 1) (s * t) (m - 1))).eval r)) := by
    rw [heval]; ring
  rw [hUd, hidx, hm_cast, hUm, hPm_val] at hF_mul
  have ht1_ne : t + 1 ≠ 0 := by linarith
  have hspow : s ^ m ≠ 0 := pow_ne_zero _ hs0.ne'
  have htpow : t ^ (m - 1) ≠ 0 := pow_ne_zero _ ht0.ne'
  have hcas_split : s * t * (chebU (s - 1) (s * t) (m - 2)).eval r ^ 2 =
      s ^ (m - 1) * t ^ (m - 1) := by rw [hcas, mul_pow]
  have hsm : s ^ m = s ^ (m - 1) * s := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  have hnum : (-s * (t + 1) * (chebU (s - 1) (s * t) (m - 2)).eval r /
        (s ^ m * t ^ (m - 1) * (t + 1) ^ 2)) *
      ((r - s * (t + 1)) * (r + (t + 1)) *
        (2 * (m : ℝ) * (-(s * t) * (chebU (s - 1) (s * t) (m - 2)).eval r))) =
      2 * (m : ℝ) * ((r - s * (t + 1)) * (r + (t + 1))) / (t + 1) := by
    calc _ = (2 * (m : ℝ) * s * (t + 1) * ((r - s * (t + 1)) * (r + (t + 1))) *
            (s * t * (chebU (s - 1) (s * t) (m - 2)).eval r ^ 2)) /
            (s ^ m * t ^ (m - 1) * (t + 1) ^ 2) := by ring
      _ = (2 * (m : ℝ) * s * (t + 1) * ((r - s * (t + 1)) * (r + (t + 1))) *
            (s ^ (m - 1) * t ^ (m - 1))) /
            ((s ^ (m - 1) * s) * t ^ (m - 1) * (t + 1) ^ 2) := by rw [hcas_split, hsm]
      _ = 2 * (m : ℝ) * ((r - s * (t + 1)) * (r + (t + 1))) / (t + 1) := by
          have hsp1 : s ^ (m - 1) ≠ 0 := pow_ne_zero _ hs0.ne'
          field_simp [hs0.ne', ht1_ne, hsp1, htpow]
  rw [hnum] at hF_mul
  have h4st : 4 * (s * t) - (r - (s - 1)) ^ 2 ≠ 0 := fun h ↦ hr_ne (by linarith)
  rw [eq_div_iff (mul_ne_zero ht1_ne h4st)]
  have hF_neg : (evenCDPoly s t m r).eval r * (4 * (s * t) - (r - (s - 1)) ^ 2) =
      2 * (m : ℝ) * ((s * (t + 1) - r) * (r + t + 1)) / (t + 1) := by
    have hmul : (evenCDPoly s t m r).eval r * (4 * (s * t) - (r - (s - 1)) ^ 2) =
        -((evenCDPoly s t m r).eval r * ((r - (s - 1)) ^ 2 - 4 * (s * t))) := by ring
    rw [hmul, hF_mul]; ring
  calc (evenCDPoly s t m r).eval r * ((t + 1) * (4 * (s * t) - (r - (s - 1)) ^ 2))
      = ((evenCDPoly s t m r).eval r * (4 * (s * t) - (r - (s - 1)) ^ 2)) * (t + 1) := by ring
    _ = (2 * (m : ℝ) * ((s * (t + 1) - r) * (r + t + 1)) / (t + 1)) * (t + 1) := by rw [hF_neg]
    _ = 2 * (m : ℝ) * ((s * (t + 1) - r) * (r + t + 1)) := div_mul_cancel₀ _ ht1_ne

/-- Trace of `evenCDPoly s t m r` evaluated at `pointCollinearityMatrix P L` equals `card P`. -/
lemma trace_evenCDPoly_eq_card [Fintype P] [DecidableEq P]
    {m s t : ℕ} [IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] (r : ℝ) :
    (Polynomial.aeval (R := ℝ) (pointCollinearityMatrix P L) (evenCDPoly s t m r)).trace =
      (Fintype.card P : ℝ) := by
  have hm : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  obtain ⟨hlt, hPm, _⟩ := aeval_evenPolyP (P := P) (L := L) (m := m) (s := s) (t := t)
  let c : ℕ → ℝ := fun j ↦
    if j < m then (evenPolyP s t j).eval r / evenKDeg s t j
    else (evenPolyP s t m).eval r / ((s : ℝ) ^ m * (t : ℝ) ^ (m - 1) * ((t : ℝ) + 1) ^ 2)
  have hpoly : evenCDPoly s t m r =
      ∑ j ∈ Finset.range (m + 1), Polynomial.C (c j) * evenPolyP s t j := by
    rw [evenCDPoly, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [c, Finset.mem_range.mp hj]
    · simp [c]
  rw [hpoly]
  refine trace_eq_card_of_poly_sum ?_ rfl fun j hj1 hjm ↦ ?_
  · have hm0 : 0 < m := by omega
    simp [c, hm0, evenKDeg, evenPolyP_zero]
  · by_cases hlt_m : j < m
    · rw [hlt j hlt_m]
      exact trace_pointDistMatrix_of_pos hj1
    · have hj_eq : j = m := by omega
      subst hj_eq
      rw [hPm, Matrix.trace_smul, trace_pointDistMatrix_of_pos hj1, smul_zero]

private lemma inv_mult_of_cheb_root [Fintype P]
    {m s t k : ℕ} [hG : IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    (hk1 : 1 ≤ k) (hkm : k < m) :
    ∃ n_k : ℕ, 0 < n_k ∧
      (1 : ℝ) / (n_k : ℝ) =
        2 * (m : ℝ) * (((s * t + 1 : ℝ) * (s + t) + (s - 1 : ℝ) * (t - 1) *
            (2 * Real.sqrt (s * t) * Real.cos ((k : ℝ) * Real.pi / m)) -
          (2 * Real.sqrt (s * t) * Real.cos ((k : ℝ) * Real.pi / m)) ^ 2)) /
          ((Fintype.card P : ℝ) * ((t : ℝ) + 1) *
            (4 * (s * t : ℝ) -
              (2 * Real.sqrt (s * t) * Real.cos ((k : ℝ) * Real.pi / m)) ^ 2)) := by
  classical
  have hm : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hs2 := HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have ht2 := HasPolygonOrder.two_le_right (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have hs_pos : (0 : ℝ) < s := by positivity
  have ht_pos : (0 : ℝ) < t := by positivity
  have hst_pos : (0 : ℝ) < (s : ℝ) * t := mul_pos hs_pos ht_pos
  let θ : ℝ := (k : ℝ) * Real.pi / m
  let y : ℝ := 2 * Real.sqrt ((s : ℝ) * t) * Real.cos θ
  let r : ℝ := (s - 1 : ℝ) + y
  have hθ_pos : 0 < θ := div_pos (mul_pos (by positivity) Real.pi_pos) (by positivity)
  have hθ_lt : θ < Real.pi := by
    rw [div_lt_iff₀ (by positivity), mul_comm Real.pi (m : ℝ)]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hkm) Real.pi_pos
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hcos_lt : Real.cos θ ^ 2 < 1 := by
    have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_pos_of_pos hsin_pos]
  have hy_sq_lt : y ^ 2 < 4 * ((s : ℝ) * t) := by
    calc y ^ 2 = 4 * Real.sqrt ((s : ℝ) * t) ^ 2 * Real.cos θ ^ 2 := by dsimp [y]; ring
      _ = 4 * ((s : ℝ) * t) * Real.cos θ ^ 2 := by rw [Real.sq_sqrt hst_pos.le]
      _ < 4 * ((s : ℝ) * t) * 1 := mul_lt_mul_of_pos_left hcos_lt (by positivity)
      _ = 4 * ((s : ℝ) * t) := mul_one _
  have hy_abs_lt : |y| < 2 * Real.sqrt ((s : ℝ) * t) := by
    have hsq : y ^ 2 < (2 * Real.sqrt ((s : ℝ) * t)) ^ 2 := by
      calc y ^ 2 < 4 * ((s : ℝ) * t) := hy_sq_lt
        _ = 4 * Real.sqrt ((s : ℝ) * t) ^ 2 := by rw [Real.sq_sqrt hst_pos.le]
        _ = (2 * Real.sqrt ((s : ℝ) * t)) ^ 2 := by ring
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq (by positivity))
  have hnum_pos : 0 < ((s : ℝ) * (t + 1) - r) * (r + t + 1) := by
    have hst_gt : 2 * Real.sqrt ((s : ℝ) * t) < (s : ℝ) * t + 1 := by
      have h1 : (Real.sqrt ((s : ℝ) * t) - 1) ^ 2 > 0 := by
        have hgt1 : 1 < (s : ℝ) * t := by
          have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs2
          have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht2
          nlinarith
        have hsqrt : 1 < Real.sqrt ((s : ℝ) * t) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt zero_le_one hgt1
        exact sq_pos_of_pos (sub_pos.mpr hsqrt)
      have hsq := Real.sq_sqrt hst_pos.le
      nlinarith
    have hsum_le : 2 * Real.sqrt ((s : ℝ) * t) ≤ (s : ℝ) + t := by
      have hsq : (2 * Real.sqrt ((s : ℝ) * t)) ^ 2 ≤ ((s : ℝ) + t) ^ 2 := by
        calc (2 * Real.sqrt ((s : ℝ) * t)) ^ 2
            = 4 * Real.sqrt ((s : ℝ) * t) ^ 2 := by ring
          _ = 4 * ((s : ℝ) * t) := by rw [Real.sq_sqrt hst_pos.le]
          _ ≤ ((s : ℝ) + t) ^ 2 := by nlinarith [sq_nonneg ((s : ℝ) - t)]
      nlinarith [Real.sqrt_nonneg ((s : ℝ) * t), show (0 : ℝ) ≤ (s : ℝ) + t by positivity]
    have h1 : 0 < (s : ℝ) * (t + 1) - r := by
      have := (abs_lt.mp hy_abs_lt).2
      dsimp [r]; linarith
    have h2 : 0 < r + t + 1 := by
      have := (abs_lt.mp hy_abs_lt).1
      dsimp [r]; linarith
    exact mul_pos h1 h2
  have hroot : (chebU (s - 1 : ℝ) (s * t : ℝ) (m - 1)).eval r = 0 := by
    simpa [r, y, θ] using chebU_eval_cos_root (s - 1 : ℝ) (s * t : ℝ) hst_pos.le hk1 hkm
  have hr_ne : (r - (s - 1 : ℝ)) ^ 2 - 4 * ((s : ℝ) * t) ≠ 0 := by
    have : r - (s - 1 : ℝ) = y := by dsimp [r]; ring
    rw [this]; linarith
  have hFr_eq := evenCDPoly_eval_cheb_root hs_pos ht_pos hm hroot hr_ne
  have h4st_pos : 0 < 4 * ((s : ℝ) * t) - (r - (s - 1 : ℝ)) ^ 2 := by
    have : r - (s - 1 : ℝ) = y := by dsimp [r]; ring
    rw [this]; linarith
  have hFr_pos : 0 < (evenCDPoly (s : ℝ) (t : ℝ) m r).eval r := by
    rw [hFr_eq]
    exact div_pos (mul_pos (mul_pos (by positivity) (by positivity)) hnum_pos)
      (mul_pos (by positivity) h4st_pos)
  obtain ⟨_, _, hann⟩ := aeval_evenPolyP (P := P) (L := L) (m := m) (s := s) (t := t)
  have hroot_ann : ((Polynomial.X - Polynomial.C ((s : ℝ) * (t + 1))) *
      (Polynomial.X + Polynomial.C ((t : ℝ) + 1)) *
      chebU (s - 1 : ℝ) (s * t : ℝ) (m - 1)).eval r = 0 := by
    simp only [Polynomial.eval_mul, hroot, mul_zero]
  have hCD := evenCDPoly_christoffelDarboux hs_pos.ne' ht_pos.ne' (by positivity) hm hroot_ann
  obtain ⟨n_k, hnk⟩ := exists_nat_trace_of_idempotent_poly hann hCD hFr_pos.ne'
  rw [trace_evenCDPoly_eq_card] at hnk
  have hcard_pos : (0 : ℝ) < (Fintype.card P : ℝ) := by
    have : Nonempty P := hG.nonempty_points
    exact_mod_cast Fintype.card_pos
  have hnk_pos : 0 < n_k := by
    by_contra h0
    have hz : (n_k : ℝ) = 0 := by exact_mod_cast (by omega : n_k = 0)
    rw [hz, zero_mul] at hnk
    linarith
  refine ⟨n_k, hnk_pos, ?_⟩
  have hnk_ne : (n_k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnk_pos.ne'
  have hinv : (1 : ℝ) / (n_k : ℝ) =
      (evenCDPoly (s : ℝ) (t : ℝ) m r).eval r / (Fintype.card P : ℝ) := by
    rw [div_eq_div_iff hnk_ne hcard_pos.ne', one_mul, hnk, mul_comm]
  rw [hinv, hFr_eq]
  have hfac : ((s : ℝ) * (t + 1) - r) * (r + t + 1) =
      (s * t + 1 : ℝ) * (s + t) + (s - 1 : ℝ) * (t - 1) * y - y ^ 2 := by
    dsimp [r]; ring
  have hry : r - (s - 1 : ℝ) = y := by dsimp [r]; ring
  rw [hfac, hry, div_div]
  have hrhs_eq' :
      2 * (m : ℝ) * ((s * t + 1 : ℝ) * (s + t) + (s - 1 : ℝ) * (t - 1) * y - y ^ 2) /
          (((t : ℝ) + 1) * (4 * (s * t : ℝ) - y ^ 2) * (Fintype.card P : ℝ)) =
        2 * (m : ℝ) * ((s * t + 1 : ℝ) * (s + t) + (s - 1 : ℝ) * (t - 1) * y - y ^ 2) /
          ((Fintype.card P : ℝ) * ((t : ℝ) + 1) * (4 * (s * t : ℝ) - y ^ 2)) := by
    ring
  rw [hrhs_eq']

/-- Feit–Higman gonality and square conditions for thick generalized `(2 * m)`-gons (`3 ≤ m`). -/
lemma niven_thick_even {m s t : ℕ}
    [hG : IsGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] (hm : 3 ≤ m) :
    (m = 3 ∧ IsSquare (s * t)) ∨ (m = 4 ∧ IsSquare (2 * s * t)) := by
  classical
  have : Finite P :=
    HasPolygonOrder.finite_points (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  cases nonempty_fintype P
  have hs2 := HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have ht2 := HasPolygonOrder.two_le_right (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have hst_pos : (0 : ℝ) < (s : ℝ) * t := by positivity
  have hcard_pos : (0 : ℝ) < (Fintype.card P : ℝ) := by
    have : Nonempty P := hG.nonempty_points
    exact_mod_cast Fintype.card_pos
  have hpair_rat : ∀ k : ℕ, 1 ≤ k → 2 * k < m →
      ∃ qsq qy : ℚ,
        (2 * Real.sqrt ((s : ℝ) * t) * Real.cos ((k : ℝ) * Real.pi / m)) ^ 2 = qsq ∧
        2 * Real.sqrt ((s : ℝ) * t) * Real.cos ((k : ℝ) * Real.pi / m) = qy := by
    intro k hk1 h2k
    have hkm : k < m := by omega
    have hmk1 : 1 ≤ m - k := by omega
    have hmkm : m - k < m := by omega
    obtain ⟨n₁, hn₁_pos, hn₁_eq⟩ :=
      inv_mult_of_cheb_root (P := P) (L := L) (m := m) (s := s) (t := t) hk1 hkm
    obtain ⟨n₂, hn₂_pos, hn₂_eq⟩ :=
      inv_mult_of_cheb_root (P := P) (L := L) (m := m) (s := s) (t := t) hmk1 hmkm
    let θ : ℝ := (k : ℝ) * Real.pi / m
    let y : ℝ := 2 * Real.sqrt ((s : ℝ) * t) * Real.cos θ
    have hcos_opp : Real.cos (((m - k : ℕ) : ℝ) * Real.pi / m) = -Real.cos θ := by
      have hang : ((m - k : ℕ) : ℝ) * Real.pi / m = Real.pi - θ := by
        rw [Nat.cast_sub (by omega)]
        dsimp [θ]; field_simp
      rw [hang, Real.cos_pi_sub]
    let y' : ℝ := 2 * Real.sqrt ((s : ℝ) * t) * Real.cos (((m - k : ℕ) : ℝ) * Real.pi / m)
    have hy' : y' = -y := by dsimp [y, y']; rw [hcos_opp]; ring
    have hden_pos : 0 < 4 * ((s : ℝ) * t) - y ^ 2 := by
      have hθ_pos : 0 < θ := div_pos (mul_pos (by positivity) Real.pi_pos) (by positivity)
      have hθ_lt : θ < Real.pi := by
        rw [div_lt_iff₀ (by positivity), mul_comm Real.pi (m : ℝ)]
        exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hkm) Real.pi_pos
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have hcos_lt : Real.cos θ ^ 2 < 1 := by
        have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        nlinarith [sq_pos_of_pos hsin_pos]
      have hsq : y ^ 2 < 4 * ((s : ℝ) * t) := by
        calc y ^ 2 = 4 * Real.sqrt ((s : ℝ) * t) ^ 2 * Real.cos θ ^ 2 := by dsimp [y]; ring
          _ = 4 * ((s : ℝ) * t) * Real.cos θ ^ 2 := by rw [Real.sq_sqrt hst_pos.le]
          _ < 4 * ((s : ℝ) * t) * 1 := mul_lt_mul_of_pos_left hcos_lt (by positivity)
          _ = 4 * ((s : ℝ) * t) := mul_one _
      linarith
    have hsum : (1 : ℝ) / (n₁ : ℝ) + (1 : ℝ) / (n₂ : ℝ) =
        4 * (m : ℝ) * ((s * t + 1 : ℝ) * (s + t) - y ^ 2) /
          ((Fintype.card P : ℝ) * ((t : ℝ) + 1) * (4 * (s * t : ℝ) - y ^ 2)) := by
      rw [hn₁_eq, hn₂_eq]
      have he1 : 2 * Real.sqrt ((s : ℝ) * t) * Real.cos ((k : ℝ) * Real.pi / m) = y := rfl
      have he2 : 2 * Real.sqrt ((s : ℝ) * t) * Real.cos (((m - k : ℕ) : ℝ) * Real.pi / m) = -y :=
        hy'
      rw [he1, he2]
      have hden_eq : 4 * (s * t : ℝ) - (-y) ^ 2 = 4 * (s * t : ℝ) - y ^ 2 := by ring
      rw [hden_eq, ← add_div]
      congr 1; ring
    have hdiff : (1 : ℝ) / (n₁ : ℝ) - (1 : ℝ) / (n₂ : ℝ) =
        4 * (m : ℝ) * ((s - 1 : ℝ) * (t - 1) * y) /
          ((Fintype.card P : ℝ) * ((t : ℝ) + 1) * (4 * (s * t : ℝ) - y ^ 2)) := by
      rw [hn₁_eq, hn₂_eq]
      have he1 : 2 * Real.sqrt ((s : ℝ) * t) * Real.cos ((k : ℝ) * Real.pi / m) = y := rfl
      have he2 : 2 * Real.sqrt ((s : ℝ) * t) * Real.cos (((m - k : ℕ) : ℝ) * Real.pi / m) = -y :=
        hy'
      rw [he1, he2]
      have hden_eq : 4 * (s * t : ℝ) - (-y) ^ 2 = 4 * (s * t : ℝ) - y ^ 2 := by ring
      rw [hden_eq, ← sub_div]
      congr 1; ring
    let qp : ℚ := ((1 : ℚ) / n₁ + (1 : ℚ) / n₂) * ((Fintype.card P : ℚ) * ((t : ℚ) + 1)) /
      (4 * (m : ℚ))
    have hqp_eq : (qp : ℝ) * (4 * ((s : ℝ) * t) - y ^ 2) =
        ((s * t + 1 : ℝ) * (s + t) - y ^ 2) := by
      have hqp_cast : (qp : ℝ) =
          ((1 : ℝ) / n₁ + (1 : ℝ) / n₂) * ((Fintype.card P : ℝ) * ((t : ℝ) + 1)) / (4 * m) := by
        dsimp [qp]; push_cast; rfl
      have hden_ne' : 4 * (s : ℝ) * t - y ^ 2 ≠ 0 := by linarith
      rw [hqp_cast, hsum]
      field_simp [hden_ne']
    have hqp_ne1 : qp ≠ 1 := by
      intro h1
      have h1r : (qp : ℝ) = 1 := by exact_mod_cast h1
      rw [h1r, one_mul] at hqp_eq
      have hgt : 4 * ((s : ℝ) * t) < (s * t + 1 : ℝ) * (s + t) := by
        have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs2
        have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht2
        nlinarith
      linarith
    let qsq : ℚ := (4 * (s : ℚ) * t * qp - ((s : ℚ) * t + 1) * (s + t)) / (qp - 1)
    have hqsq : y ^ 2 = qsq := by
      have hq1 : (qp : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hqp_ne1)
      have hlin : ((qp : ℝ) - 1) * y ^ 2 =
          4 * (s : ℝ) * t * (qp : ℝ) - ((s : ℝ) * t + 1) * (s + t) := by linarith
      dsimp [qsq]; push_cast
      rw [eq_div_iff hq1]; linarith
    let qy : ℚ := ((1 : ℚ) / n₁ - (1 : ℚ) / n₂) *
      ((Fintype.card P : ℚ) * ((t : ℚ) + 1) * (4 * (s : ℚ) * t - qsq)) /
      (4 * (m : ℚ) * (((s : ℚ) - 1) * ((t : ℚ) - 1)))
    have hqy : y = qy := by
      have hs1_ne : (s : ℝ) - 1 ≠ 0 := by
        have hs_ge : (2 : ℝ) ≤ s := by exact_mod_cast hs2
        linarith
      have ht1_ne : (t : ℝ) - 1 ≠ 0 := by
        have ht_ge : (2 : ℝ) ≤ t := by exact_mod_cast ht2
        linarith
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hden_ne' : 4 * (s : ℝ) * t - y ^ 2 ≠ 0 := by linarith
      dsimp [qy]; push_cast
      rw [← hqsq, hdiff]
      field_simp [hden_ne', hs1_ne, ht1_ne, hm_ne]
    exact ⟨qsq, qy, hqsq, hqy⟩
  obtain ⟨qsq1, qy1, hqsq1, hqy1⟩ := hpair_rat 1 le_rfl (by omega)
  have hcos2_rat : ∃ qc : ℚ, Real.cos ((2 / m : ℚ) * Real.pi) = qc := by
    refine ⟨qsq1 / (2 * ((s : ℚ) * t)) - 1, ?_⟩
    have hy1_sq : (2 * Real.sqrt ((s : ℝ) * t) * Real.cos ((1 : ℕ) * Real.pi / m)) ^ 2 =
        2 * ((s : ℝ) * t) * (1 + Real.cos (2 * (Real.pi / m))) := by
      have h2 := Real.cos_two_mul (Real.pi / m)
      calc (2 * Real.sqrt ((s : ℝ) * t) * Real.cos ((1 : ℕ) * Real.pi / m)) ^ 2
          = 4 * Real.sqrt ((s : ℝ) * t) ^ 2 * Real.cos (Real.pi / m) ^ 2 := by simp; ring
        _ = 4 * ((s : ℝ) * t) * Real.cos (Real.pi / m) ^ 2 := by rw [Real.sq_sqrt hst_pos.le]
        _ = 2 * ((s : ℝ) * t) * (1 + Real.cos (2 * (Real.pi / m))) := by rw [h2]; ring
    have hang : ((2 / m : ℚ) : ℝ) * Real.pi = 2 * (Real.pi / m) := by push_cast; ring
    rw [hang]; push_cast
    rw [← hqsq1, hy1_sq]
    field_simp [hst_pos.ne']; ring
  have hbnd : (2 / m : ℚ) ∈ Set.Icc (0 : ℚ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : 2 ≤ m)
  have hniv := niven_angle_div_pi_eq hcos2_rat hbnd
  have hm_cases : m = 3 ∨ m = 4 ∨ m = 6 := by
    rcases hniv with h | h | h | h | h
    · have : (0 : ℚ) < 2 / m := by positivity
      linarith
    · have hm_ne : (m : ℚ) ≠ 0 := by positivity
      have h6 : (m : ℚ) = 6 := by field_simp [hm_ne] at h; linarith
      right; right; exact_mod_cast h6
    · have hm_ne : (m : ℚ) ≠ 0 := by positivity
      have h4 : (m : ℚ) = 4 := by field_simp [hm_ne] at h; linarith
      right; left; exact_mod_cast h4
    · have hm_ne : (m : ℚ) ≠ 0 := by positivity
      have h3 : (m : ℚ) = 3 := by field_simp [hm_ne] at h; linarith
      left; exact_mod_cast h3
    · have hm_ne : (m : ℚ) ≠ 0 := by positivity
      have h2 : (m : ℚ) = 2 := by
        have h1 : (2 : ℚ) / (m : ℚ) = 1 := h
        field_simp [hm_ne] at h1
        linarith
      have hm2 : m = 2 := by exact_mod_cast h2
      omega
  rcases hm_cases with rfl | rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    have hcos3 : Real.cos ((1 : ℕ) * Real.pi / (3 : ℕ)) = 1 / 2 := by simp
    rw [hcos3] at hqy1
    have hsq_rat : Real.sqrt ((s * t : ℕ) : ℝ) = (qy1 : ℝ) := by
      rw [Nat.cast_mul]; linarith
    have hnot_irr : ¬ Irrational (Real.sqrt ((s * t : ℕ) : ℝ)) := fun hirr ↦
      hirr ⟨qy1, hsq_rat.symm⟩
    exact Classical.not_not.mp (mt irrational_sqrt_natCast_iff.mpr hnot_irr)
  · right
    refine ⟨rfl, ?_⟩
    have hcos4 : Real.cos ((1 : ℕ) * Real.pi / (4 : ℕ)) = Real.sqrt 2 / 2 := by simp
    rw [hcos4] at hqy1
    have hmul_sq : Real.sqrt ((s : ℝ) * t) * Real.sqrt 2 = Real.sqrt ((2 * s * t : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul hst_pos.le 2]
      congr 1; push_cast; ring
    have hsq_rat : Real.sqrt ((2 * s * t : ℕ) : ℝ) = (qy1 : ℝ) := by
      rw [← hmul_sq]; linarith
    have hnot_irr : ¬ Irrational (Real.sqrt ((2 * s * t : ℕ) : ℝ)) := fun hirr ↦
      hirr ⟨qy1, hsq_rat.symm⟩
    exact Classical.not_not.mp (mt irrational_sqrt_natCast_iff.mpr hnot_irr)
  · exfalso
    obtain ⟨_, qy2, _, hqy2⟩ := hpair_rat 2 (by decide) (by decide)
    have hcos6 : Real.cos ((1 : ℕ) * Real.pi / (6 : ℕ)) = Real.sqrt 3 / 2 := by simp
    have hcos3 : Real.cos ((2 : ℕ) * Real.pi / (6 : ℕ)) = 1 / 2 := by
      have hang : ((2 : ℕ) : ℝ) * Real.pi / (6 : ℕ) = Real.pi / 3 := by push_cast; ring
      rw [hang, Real.cos_pi_div_three]
    rw [hcos6] at hqy1
    rw [hcos3] at hqy2
    have h1 : Real.sqrt ((s : ℝ) * t) * Real.sqrt 3 = qy1 := by linarith
    have h2 : Real.sqrt ((s : ℝ) * t) = qy2 := by linarith
    have hqy2_ne : (qy2 : ℝ) ≠ 0 := by rw [← h2]; positivity
    have h3 : Real.sqrt (3 : ℕ) = (qy1 / qy2 : ℚ) := by
      push_cast
      rw [eq_div_iff hqy2_ne, ← h2, mul_comm, h1]
    exact (Nat.Prime.irrational_sqrt Nat.prime_three) ⟨qy1 / qy2, h3.symm⟩

/-- Feit–Higman divisibility condition `(s + t) ∣ (s * t * (1 + s * t))` for thick generalized
quadrangles. -/
lemma dvd_of_quadrangle_order
    {s t : ℕ} [hG : IsGeneralizedPolygon P L 4] [HasPolygonOrder P L s t] :
    (s + t) ∣ (s * t * (1 + s * t)) := by
  classical
  have : Finite P :=
    HasPolygonOrder.finite_points (P := P) (L := L) (n := 4) (s := s) (t := t)
  cases nonempty_fintype P
  have hs := HasPolygonOrder.two_le_left (P := P) (L := L) (n := 4) (s := s) (t := t)
  have ht := HasPolygonOrder.two_le_right (P := P) (L := L) (n := 4) (s := s) (t := t)
  have hst_pos : (0 : ℝ) < (s : ℝ) * t := by positivity
  have hcard : (Fintype.card P : ℝ) = ((s : ℝ) + 1) * (1 + (s : ℝ) * t) := by
    exact_mod_cast fintypeCard_points_four (P := P) (L := L) (s := s) (t := t)
  obtain ⟨n₁, _, hn₁⟩ := inv_mult_of_cheb_root (P := P) (L := L) (m := 2) (s := s) (t := t) (k := 1)
    le_rfl (by decide)
  have hcos2 : Real.cos ((1 : ℕ) * Real.pi / (2 : ℕ)) = 0 := by
    have : ((1 : ℕ) : ℝ) * Real.pi / (2 : ℕ) = Real.pi / 2 := by norm_num
    rw [this, Real.cos_pi_div_two]
  rw [hcos2, mul_zero, mul_zero, add_zero, zero_pow two_ne_zero, sub_zero, sub_zero] at hn₁
  have hm_eq : (n₁ : ℝ) * ((s : ℝ) + t) = (s : ℝ) * t * ((s + 1 : ℝ) * (t + 1)) := by
    have hden_ne : (Fintype.card P : ℝ) * ((t : ℝ) + 1) * (4 * ((s : ℝ) * t)) ≠ 0 := by
      have : Nonempty P := hG.nonempty_points
      have : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
      positivity
    have hcross : (Fintype.card P : ℝ) * ((t : ℝ) + 1) * (4 * ((s : ℝ) * t)) =
        (n₁ : ℝ) * (4 * ((s * t + 1 : ℝ) * (s + t))) := by
      have hn1_ne : (n₁ : ℝ) ≠ 0 := by positivity
      have h0 := (div_eq_div_iff hn1_ne hden_ne).mp hn₁
      norm_num at h0
      linarith
    rw [hcard] at hcross
    have hmul : 4 * (1 + (s : ℝ) * t) *
          ((n₁ : ℝ) * ((s : ℝ) + t) - (s : ℝ) * t * ((s + 1 : ℝ) * (t + 1))) = 0 := by
      linear_combination -hcross
    have hfac_pos : 0 < 4 * (1 + (s : ℝ) * t) := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hfac_pos.ne')
  have hnat : n₁ * (s + t) = s * t * ((s + 1) * (t + 1)) := by exact_mod_cast hm_eq
  have hdvd_full : (s + t) ∣ s * t * ((s + 1) * (t + 1)) := ⟨n₁, by rw [← hnat, mul_comm]⟩
  have hsplit : s * t * ((s + 1) * (t + 1)) = s * t * (1 + s * t) + s * t * (s + t) := by ring
  rw [hsplit] at hdvd_full
  exact (Nat.dvd_add_left (dvd_mul_left (s + t) (s * t))).mp hdvd_full

end EvenBoseMesner

end Papers.arxiv_2511_07697
