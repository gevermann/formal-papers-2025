module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2511_20771.StretchSwitchRouting

import Mathlib.Tactic.Linarith

/-!
# Upper-Triangle Binary Out-Tree Embedding in Stretch Gadgets

This module proves `exists_upper_triangle_embed`: any binary out-tree `B` rooted at `v` with
`d ≥ 3` leaves embeds (up to subdivision) into the upper triangle `{v} ∪ {u_{i,j}, u'_{i,j},
u_{d,j}}` of the stretch gadget, mapping its `d` leaves bijectively onto `{rowIn 1 s}`.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

section UpperTriangle

variable {V : Type*} [DecidableEq V]

/-- Entry vertex of level `i` (`2 ≤ i ≤ d`) at 0-based slot `s < i` in the upper triangle. -/
def triEntry (d i s : ℕ) : GadgetVert :=
  if i < d then .u i (s + 1)
  else if s = 0 then .w 1 1 1
  else if s = d - 1 then .w 1 (d - 1) 2
  else .u d (s + 1)

/-- Exit vertex of level `i` (`2 ≤ i ≤ d - 1`) at 0-based slot `s < i` in the upper triangle. -/
def triExit (i s : ℕ) : GadgetVert :=
  if s = 0 ∨ s = i - 1 then .u i (s + 1) else .u' i (s + 1)

private theorem triEntry_valid {d i s : ℕ} (hd : 3 ≤ d) (hi1 : 2 ≤ i) (hi2 : i ≤ d) (hs : s < i) :
    IsGadgetVert d (triEntry d i s) := by
  unfold triEntry
  split_ifs <;> simp only [isGadgetVert_u, isGadgetVert_w, true_and] <;>
    first | (left; omega) | (right; omega) | omega

private theorem triExit_valid {d i s : ℕ} (_ : 3 ≤ d) (hi1 : 2 ≤ i) (hi2 : i ≤ d - 1)
    (hs : s < i) : IsGadgetVert d (triExit i s) := by
  unfold triExit
  split_ifs <;> simp only [isGadgetVert_u, isGadgetVert_u'] <;> first | (left; omega) | omega

private theorem triEntry_to_exit {d i s : ℕ} (hd : 3 ≤ d) (hi1 : 2 ≤ i) (hi2 : i ≤ d - 1)
    (hs1 : 0 < s) (hs2 : s < i - 1) :
    Sum.inl (triExit i s) ∈ stretchSucc d hd (.inr (triEntry d i s)) := by
  unfold triEntry triExit
  have h1 : i < d := by omega
  have h2 : ¬ (s = 0 ∨ s = i - 1) := by omega
  simp only [h1, h2, ↓reduceIte, stretchSucc_u]
  split_ifs <;> simp <;> omega

private theorem triExit_to_left {d i s : ℕ} (hd : 3 ≤ d) (hi1 : 2 ≤ i) (hi2 : i ≤ d - 1)
    (hs : s < i) :
    Sum.inl (triEntry d (i + 1) s) ∈ stretchSucc d hd (.inr (triExit i s)) := by
  unfold triExit triEntry
  split_ifs <;> simp only [stretchSucc_u, stretchSucc_u'] <;> (try split_ifs) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq,
      GadgetVert.u.injEq, GadgetVert.w.injEq, reduceCtorEq, true_and, and_true,
      false_or, true_or, or_true] <;>
    first | (left; omega) | omega

private theorem triExit_to_right {d i s : ℕ} (hd : 3 ≤ d) (hi1 : 2 ≤ i) (hi2 : i ≤ d - 1)
    (hs : s < i) :
    Sum.inl (triEntry d (i + 1) (s + 1)) ∈ stretchSucc d hd (.inr (triExit i s)) := by
  unfold triExit triEntry
  rcases (by omega : s = 0 ∨ s = i - 1 ∨ (0 < s ∧ s < i - 1)) with rfl | rfl | ⟨hs1, hs2⟩
  · by_cases hilt : i < d - 1
    · have h1 : i + 1 < d := by omega
      simp [hilt, h1, stretchSucc_u]
    · have hi_eq : i = d - 1 := by omega
      subst hi_eq
      have h1 : ¬ d - 1 + 1 < d := by omega
      have h2 : ¬ (1 : ℕ) = d - 1 := by omega
      simp [h1, h2, stretchSucc_u]
  · by_cases hilt : i < d - 1
    · have h1 : ¬ i = 1 := by omega
      have h2 : i - 1 + 1 = i := by omega
      have h3 : i + 1 < d := by omega
      simp [h2, h1, hilt, h3, stretchSucc_u]
    · have hi_eq : i = d - 1 := by omega
      subst hi_eq
      have h1 : ¬ d - 1 = 1 := by omega
      have h2 : d - 1 - 1 + 1 = d - 1 := by omega
      have h3 : ¬ d - 1 + 1 < d := by omega
      have h4 : ¬ d - 1 = 0 := by omega
      simp [h2, h1, h3, h4, stretchSucc_u]
  · have h1 : ¬ (s = 0 ∨ s = i - 1) := by omega
    by_cases hilt : i + 1 < d
    · simp [h1, hilt, stretchSucc_u']
    · have h3 : ¬ s + 1 = d - 1 := by omega
      have hi_eq : i + 1 = d := by omega
      simp [h1, h3, hi_eq, stretchSucc_u']

private theorem gadgetRank_lt_triEntry {d i s : ℕ} (hd : 3 ≤ d) (_ : 2 ≤ i) (hi2 : i ≤ d)
    (_ : s < i) : i * (2 * d) + 1 ≤ gadgetRank d (triEntry d i s) := by
  unfold triEntry
  split_ifs <;> simp only [gadgetRank_u, gadgetRank_w]
  · omega
  · have : i * (2 * d) ≤ (d + 1) * (2 * d) := Nat.mul_le_mul_right _ (by omega)
    omega
  · have : i * (2 * d) ≤ (d + 1) * (2 * d) := Nat.mul_le_mul_right _ (by omega)
    omega
  · have : i * (2 * d) ≤ d * (2 * d) := Nat.mul_le_mul_right _ hi2
    omega

private theorem triEntry_inj {d i s₁ s₂ : ℕ} (_ : 3 ≤ d) (_ : 2 ≤ i) (_ : i ≤ d)
    (_ : s₁ < i) (_ : s₂ < i) (hEq : triEntry d i s₁ = triEntry d i s₂) : s₁ = s₂ := by
  unfold triEntry at hEq
  split_ifs at hEq <;>
    simp only [GadgetVert.u.injEq, GadgetVert.w.injEq] at hEq <;> omega

private theorem triExit_inj {i s₁ s₂ : ℕ} (_ : s₁ < i) (_ : s₂ < i)
    (hEq : triExit i s₁ = triExit i s₂) : s₁ = s₂ := by
  unfold triExit at hEq
  split_ifs at hEq <;>
    simp only [GadgetVert.u.injEq, GadgetVert.u'.injEq] at hEq <;> omega

/-- Advance a single frontier vertex `F s` along one gadget arc `g_old → g_new` by subdividing
the unique incoming arc `(parent(F s), F s)` with a fresh vertex `z` mapped to `alloc g_old` and
re-mapping `F s` to `alloc g_new`. -/
private theorem advance_one_frontier_slot [Infinite V] {d i : ℕ} (hd : 3 ≤ d) {v : V}
    {child : Fin d → V} {alloc : GadgetVert → V}
    (_ : ∀ g, IsGadgetVert d g → alloc g ≠ v ∧ ∀ m : Fin d, alloc g ≠ child m)
    (halloc_inj : ∀ g₁ g₂, IsGadgetVert d g₁ → IsGadgetVert d g₂ → alloc g₁ = alloc g₂ → g₁ = g₂)
    {B B₀ : FinDigraph V} (hB : B.IsOutTree) (hBr : B.root hB.isRooted = v)
    (hsub₀ : IsSubdivisionOf B₀ B) {F : Fin i → V} {target : Fin i → GadgetVert}
    {φ₀ : V → V}
    (hF_mem : ∀ s, F s ∈ B₀.verts)
    (hF_ne_v : ∀ s, F s ≠ v)
    (hF_anti : ∀ s₁ s₂, s₁ ≠ s₂ → ¬ B₀.Reaches (F s₁) (F s₂))
    (hF_below : ∀ x ∈ B₀.verts, (∃ s, B₀.Reaches (F s) x) → x ∈ B.verts)
    (htgt_val : ∀ s, IsGadgetVert d (target s))
    (hφ₀v : φ₀ v = v)
    (hφ₀F : ∀ s, φ₀ (F s) = alloc (target s))
    (hφ₀_strict : ∀ x, (∃ s, B₀.StrictReaches x (F s)) → x ≠ v →
      ∃ g, IsGadgetVert d g ∧ (∀ a b c, g ≠ .w a b c) ∧ φ₀ x = alloc g)
    (hφ₀_inj : ∀ x y, (∃ s, B₀.Reaches x (F s)) → (∃ s, B₀.Reaches y (F s)) → φ₀ x = φ₀ y → x = y)
    (hφ₀_arcs : ∀ e ∈ B₀.arcs, (∃ s, B₀.Reaches e.2 (F s)) →
      (φ₀ e.1, φ₀ e.2) ∈ stretchGadgetArcs v hd child alloc)
    (s₀ : Fin i) (g_new : GadgetVert)
    (hg_new_val : IsGadgetVert d g_new)
    (hg_arc : Sum.inl g_new ∈ stretchSucc d hd (.inr (target s₀)))
    (hg_old_notW : ∀ a b c, target s₀ ≠ .w a b c)
    (hg_new_fresh : ∀ x, (∃ s, B₀.Reaches x (F s)) → x ≠ F s₀ → φ₀ x ≠ alloc g_new) :
    ∃ (B₁ : FinDigraph V) (φ₁ : V → V),
      IsSubdivisionOf B₁ B₀ ∧
      (∀ s, F s ∈ B₁.verts) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → ¬ B₁.Reaches (F s₁) (F s₂)) ∧
      (∀ ℓ ∈ B.leaves, (∃ s, B₀.Reaches (F s) ℓ) → ∃ s, B₁.Reaches (F s) ℓ) ∧
      (∀ x ∈ B₁.verts, (∃ s, B₁.Reaches (F s) x) → x ∈ B.verts) ∧
      φ₁ v = v ∧
      (∀ s, φ₁ (F s) = alloc (if s = s₀ then g_new else target s)) ∧
      (∀ x, (∃ s, B₁.StrictReaches x (F s)) → x ≠ v →
        ∃ g, IsGadgetVert d g ∧ (∀ a b c, g ≠ .w a b c) ∧ φ₁ x = alloc g ∧
          (g = target s₀ ∨ ∃ y, (∃ s, B₀.StrictReaches y (F s)) ∧ y ≠ v ∧ φ₀ y = alloc g)) ∧
      (∀ x y, (∃ s, B₁.Reaches x (F s)) → (∃ s, B₁.Reaches y (F s)) → φ₁ x = φ₁ y → x = y) ∧
      (∀ e ∈ B₁.arcs, (∃ s, B₁.Reaches e.2 (F s)) →
        (φ₁ e.1, φ₁ e.2) ∈ stretchGadgetArcs v hd child alloc) := by
  obtain ⟨hB₀_ot, _, hB₀_root⟩ := hsub₀.isOutTree hB
  have hB₀_r : B₀.root hB₀_ot.isRooted = v := (hB₀_root hB₀_ot.isRooted).1.trans hBr
  have hne_r : F s₀ ≠ B₀.root hB₀_ot.isRooted := hB₀_r.symm ▸ hF_ne_v s₀
  set p := hB₀_ot.parent (hF_mem s₀) hne_r
  have hpF : (p, F s₀) ∈ B₀.arcs := hB₀_ot.parent_arc (hF_mem s₀) hne_r
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset B₀.verts
  let B₁ := subdivArc B₀ p (F s₀) z hpF hz
  have hstep : IsSubdivStep B₀ B₁ := isSubdivStep_subdivArc hpF hz
  have hB₁v : B₁.verts = insert z B₀.verts := subdivArc_verts hpF hz
  have hB₁a : B₁.arcs = insert (p, z) (insert (z, F s₀) (B₀.arcs.erase (p, F s₀))) :=
    subdivArc_arcs hpF hz
  have hB₁_ot : B₁.IsOutTree := (hstep.isOutTree hB₀_ot).1
  let φ₁ : V → V := fun x =>
    if x = z then alloc (target s₀) else if x = F s₀ then alloc g_new else φ₀ x
  have hR_old : ∀ {a b}, a ∈ B₀.verts → b ∈ B₀.verts → (B₁.Reaches a b ↔ B₀.Reaches a b) :=
    fun ha hb => subdivArc_reaches_old_iff hpF hz ha hb
  have hR_to_z : ∀ {a}, a ∈ B₀.verts → (B₁.Reaches a z ↔ B₀.StrictReaches a (F s₀)) :=
    fun ha => subdivArc_reaches_to_new_iff hB₀_ot hpF hz ha
  have hR_from_z : ∀ {b}, b ∈ B₀.verts → (B₁.Reaches z b ↔ B₀.Reaches (F s₀) b) :=
    fun hb => subdivArc_reaches_from_new_iff hpF hz hb
  have hAbove_iff : ∀ x, (∃ s, B₁.Reaches x (F s)) ↔ x = z ∨ ∃ s, B₀.Reaches x (F s) := by
    intro x
    constructor
    · rintro ⟨s, hxs⟩
      by_cases hxz : x = z
      · exact Or.inl hxz
      · have hxB₀ : x ∈ B₀.verts := (Finset.mem_insert.mp (hB₁v ▸ hxs.src_mem)).resolve_left hxz
        exact Or.inr ⟨s, (hR_old hxB₀ (hF_mem s)).mp hxs⟩
    · rintro (rfl | ⟨s, hxs⟩)
      · exact ⟨s₀, (hR_from_z (hF_mem s₀)).mpr (reaches_refl (hF_mem s₀))⟩
      · exact ⟨s, (hR_old hxs.src_mem (hF_mem s)).mpr hxs⟩
  have hStrict_iff : ∀ x, (∃ s, B₁.StrictReaches x (F s)) ↔
      x = z ∨ ∃ s, B₀.StrictReaches x (F s) := by
    intro x
    constructor
    · rintro ⟨s, hxs⟩
      by_cases hxz : x = z
      · exact Or.inl hxz
      · have hxB₀ : x ∈ B₀.verts :=
          (Finset.mem_insert.mp (hB₁v ▸ hxs.reaches.src_mem)).resolve_left hxz
        exact Or.inr ⟨s, (hR_old hxB₀ (hF_mem s)).mp hxs.reaches, hxs.ne⟩
    · rintro (rfl | ⟨s, hxs⟩)
      · exact ⟨s₀, (hR_from_z (hF_mem s₀)).mpr (reaches_refl (hF_mem s₀)),
          fun h => hz (h ▸ hF_mem s₀)⟩
      · exact ⟨s, (hR_old hxs.reaches.src_mem (hF_mem s)).mpr hxs.reaches, hxs.ne⟩
  have hzv : v ≠ z := fun h => hz (h ▸ hB₀_r ▸ B₀.root_mem_verts hB₀_ot.isRooted)
  refine ⟨B₁, φ₁, Relation.ReflTransGen.single hstep,
    fun s => hB₁v ▸ Finset.mem_insert_of_mem (hF_mem s),
    fun s₁ s₂ hne hr => hF_anti s₁ s₂ hne ((hR_old (hF_mem s₁) (hF_mem s₂)).mp hr),
    fun ℓ hℓ ⟨s, hsℓ⟩ => ⟨s, (hR_old (hF_mem s) hsℓ.tgt_mem).mpr hsℓ⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx ⟨s, hFx⟩
    by_cases hxz : x = z
    · subst hxz
      have hst := (hR_to_z (hF_mem s)).mp hFx
      by_cases hss : s = s₀
      · subst hss; exact absurd rfl hst.ne
      · exact absurd hst.reaches (hF_anti s s₀ hss)
    · have hxB₀ : x ∈ B₀.verts := (Finset.mem_insert.mp (hB₁v ▸ hx)).resolve_left hxz
      exact hF_below x hxB₀ ⟨s, (hR_old (hF_mem s) hxB₀).mp hFx⟩
  · simp [φ₁, hzv, (hF_ne_v s₀).symm, hφ₀v]
  · intro s
    have hFz : F s ≠ z := fun h => hz (h ▸ hF_mem s)
    by_cases hss : s = s₀
    · subst hss; simp [φ₁, hFz]
    · have hFne : F s ≠ F s₀ := fun h =>
        hF_anti s s₀ hss (by rw [h]; exact reaches_refl (hF_mem s₀))
      simp [φ₁, hFz, hFne, hss, hφ₀F s]
  · intro x hx hxv
    rcases (hStrict_iff x).mp hx with rfl | ⟨s, hxs⟩
    · exact ⟨target s₀, htgt_val s₀, hg_old_notW, by simp [φ₁], Or.inl rfl⟩
    · have hxz : x ≠ z := fun h => hz (h ▸ hxs.reaches.src_mem)
      have hxF : x ≠ F s₀ := by
        rintro rfl
        by_cases hss : s = s₀
        · subst hss; exact hxs.ne rfl
        · exact hF_anti s₀ s (Ne.symm hss) hxs.reaches
      obtain ⟨g, hg, hnotW, hφx⟩ := hφ₀_strict x ⟨s, hxs⟩ hxv
      exact ⟨g, hg, hnotW, by simp [φ₁, hxz, hxF, hφx], Or.inr ⟨x, ⟨s, hxs⟩, hxv, hφx⟩⟩
  · intro x y hx hy hφ
    have hEq_z : ∀ w, (∃ s, B₀.Reaches w (F s)) → w ≠ F s₀ → φ₀ w = alloc (target s₀) → False := by
      intro w hw hne hEq
      exact hne (hφ₀_inj w (F s₀) hw ⟨s₀, reaches_refl (hF_mem s₀)⟩ (hEq.trans (hφ₀F s₀).symm))
    rcases (hAbove_iff x).mp hx with hxz_eq | hx₀ <;> rcases (hAbove_iff y).mp hy with hyz_eq | hy₀
    · exact hxz_eq.trans hyz_eq.symm
    · rw [hxz_eq] at hφ
      have hyz : y ≠ z := fun h => hz (h ▸ hy₀.choose_spec.src_mem)
      dsimp only [φ₁] at hφ
      simp only [↓reduceIte, hyz] at hφ
      by_cases hyF : y = F s₀
      · simp only [hyF, ↓reduceIte] at hφ
        have := halloc_inj _ _ (htgt_val s₀) hg_new_val hφ
        rw [this] at hg_arc
        exact absurd (gadgetRank_lt_of_arc hd hg_new_val hg_arc) (Nat.lt_irrefl _)
      · simp only [hyF, ↓reduceIte] at hφ
        exact absurd hφ.symm (hEq_z y hy₀ hyF)
    · rw [hyz_eq] at hφ
      have hxz : x ≠ z := fun h => hz (h ▸ hx₀.choose_spec.src_mem)
      dsimp only [φ₁] at hφ
      simp only [↓reduceIte, hxz] at hφ
      by_cases hxF : x = F s₀
      · simp only [hxF, ↓reduceIte] at hφ
        have := halloc_inj _ _ hg_new_val (htgt_val s₀) hφ
        rw [this] at hg_arc
        exact absurd (gadgetRank_lt_of_arc hd (htgt_val s₀) hg_arc) (Nat.lt_irrefl _)
      · simp only [hxF, ↓reduceIte] at hφ
        exact absurd hφ (hEq_z x hx₀ hxF)
    · have hxz : x ≠ z := fun h => hz (h ▸ hx₀.choose_spec.src_mem)
      have hyz : y ≠ z := fun h => hz (h ▸ hy₀.choose_spec.src_mem)
      dsimp only [φ₁] at hφ
      simp only [hxz, hyz, ↓reduceIte] at hφ
      by_cases hxF : x = F s₀ <;> by_cases hyF : y = F s₀
      · exact hxF.trans hyF.symm
      · simp only [hxF, hyF, ↓reduceIte] at hφ
        exact absurd hφ.symm (hg_new_fresh y hy₀ hyF)
      · simp only [hxF, hyF, ↓reduceIte] at hφ
        exact absurd hφ (hg_new_fresh x hx₀ hxF)
      · simp only [hxF, hyF, ↓reduceIte] at hφ
        exact hφ₀_inj x y hx₀ hy₀ hφ
  · intro e he he2
    rw [hB₁a] at he
    rcases Finset.mem_insert.mp he with rfl | h2
    · have hpz : p ≠ z := fun h => hz (h ▸ B₀.fst_mem_verts hpF)
      have hpF_ne : p ≠ F s₀ := B₀.loopless hpF
      have h1 : φ₁ p = φ₀ p := by simp [φ₁, hpz, hpF_ne]
      have h2 : φ₁ z = φ₀ (F s₀) := by simp [φ₁, hφ₀F s₀]
      rw [h1, h2]
      exact hφ₀_arcs (p, F s₀) hpF ⟨s₀, reaches_refl (hF_mem s₀)⟩
    · rcases Finset.mem_insert.mp h2 with rfl | h4
      · have hFz : F s₀ ≠ z := fun h => hz (h ▸ hF_mem s₀)
        have h1 : φ₁ z = alloc (target s₀) := by simp [φ₁]
        have h2 : φ₁ (F s₀) = alloc g_new := by simp [φ₁, hFz]
        rw [h1, h2, mem_stretchGadgetArcs_iff]
        exact ⟨.inr (target s₀), .inl g_new, htgt_val s₀, hg_arc, rfl⟩
      · obtain ⟨hne, heB₀⟩ := Finset.mem_erase.mp h4
        have he1z : e.1 ≠ z := fun h => hz (h ▸ B₀.fst_mem_verts heB₀)
        have he2z : e.2 ≠ z := fun h => hz (h ▸ B₀.snd_mem_verts heB₀)
        have he2_ab : ∃ s, B₀.Reaches e.2 (F s) := ((hAbove_iff e.2).mp he2).resolve_left he2z
        have he2_ne_F : e.2 ≠ F s₀ := by
          rintro hEq
          have heB₀' : (e.1, F s₀) ∈ B₀.arcs := by rw [← hEq]; exact heB₀
          have hpEq := hB₀_ot.eq_parent (hF_mem s₀) hne_r heB₀'
          exact hne (Prod.ext hpEq hEq)
        have he1_ne_F : e.1 ≠ F s₀ := by
          rintro hEq
          obtain ⟨s, hs⟩ := he2_ab
          have hst : B₀.StrictReaches (F s₀) (F s) :=
            hB₀_ot.isDAG.strictReaches_of_strict_reaches (strictReaches_of_arc (hEq ▸ heB₀)) hs
          by_cases hss : s = s₀
          · subst hss; exact hst.ne rfl
          · exact hF_anti s₀ s (Ne.symm hss) hst.reaches
        have h1 : φ₁ e.1 = φ₀ e.1 := by simp [φ₁, he1z, he1_ne_F]
        have h2 : φ₁ e.2 = φ₀ e.2 := by simp [φ₁, he2z, he2_ne_F]
        rw [h1, h2]
        exact hφ₀_arcs e heB₀ he2_ab

/-- Upper-triangle embedding: every binary out-tree `B` rooted at `v` with `d ≥ 3` leaves admits a
subdivision `B_u`, a bijection `F : Fin d → V` onto `B.leaves`, and a vertex map `φ : V → V`
injective on `B_u.verts` mapping `v ↦ v`, `F s ↦ alloc (rowIn 1 s.1)`, internal vertices into the
upper triangle (`u_{i,j}, u'_{i,j}, u_{d,j}`), and all arcs into `stretchGadgetArcs`. -/
theorem exists_upper_triangle_embed [Infinite V] {d : ℕ} (hd : 3 ≤ d) {v : V}
    {child : Fin d → V} {alloc : GadgetVert → V}
    (halloc_fresh : ∀ g, IsGadgetVert d g → alloc g ≠ v ∧ ∀ m : Fin d, alloc g ≠ child m)
    (halloc_inj : ∀ g₁ g₂, IsGadgetVert d g₁ → IsGadgetVert d g₂ → alloc g₁ = alloc g₂ → g₁ = g₂)
    {B : FinDigraph V} (hB : B.IsOutTree) (hBr : B.root hB.isRooted = v)
    (hBL : B.leaves = Finset.univ.image child) (hchild_inj : Function.Injective child)
    (hB_bin : ∀ x ∈ B.verts, x ∉ B.leaves → B.outDeg x = 2) :
    ∃ (B_u : FinDigraph V) (F : Fin d → V) (φ : V → V),
      IsSubdivisionOf B_u B ∧
      Function.Injective F ∧
      (∀ s : Fin d, F s ∈ B.leaves) ∧
      φ v = v ∧
      (∀ s : Fin d, φ (F s) = alloc (rowIn 1 s.1)) ∧
      (∀ x ∈ B_u.verts, x ≠ v → x ∉ B.leaves →
        ∃ g, IsGadgetVert d g ∧ (∀ i j k, g ≠ .w i j k) ∧ φ x = alloc g) ∧
      Set.InjOn φ (B_u.verts : Set V) ∧
      (∀ e ∈ B_u.arcs, (φ e.1, φ e.2) ∈ stretchGadgetArcs v hd child alloc) := by
  let Above (D : FinDigraph V) {i : ℕ} (F : Fin i → V) (x : V) : Prop :=
    ∃ s : Fin i, D.Reaches x (F s)
  let StrictAbove (D : FinDigraph V) {i : ℕ} (F : Fin i → V) (x : V) : Prop :=
    ∃ s : Fin i, D.StrictReaches x (F s)
  have hB_card_leaves : B.leaves.card = d := by
    rw [hBL, Finset.card_image_of_injective _ hchild_inj, Finset.card_fin]
  have hlevel : ∀ i (hi1 : 2 ≤ i) (hi2 : i ≤ d),
      ∃ (B_i : FinDigraph V) (F : Fin i → V) (φ : V → V),
        IsSubdivisionOf B_i B ∧
        Function.Injective F ∧
        (∀ s : Fin i, F s ∈ B_i.verts) ∧
        (∀ s : Fin i, F s ≠ v) ∧
        (∀ s₁ s₂ : Fin i, s₁ ≠ s₂ → ¬ B_i.Reaches (F s₁) (F s₂)) ∧
        (∀ ℓ ∈ B.leaves, ∃ s : Fin i, B_i.Reaches (F s) ℓ) ∧
        (∀ x ∈ B_i.verts, (∃ s : Fin i, B_i.Reaches (F s) x) → x ∈ B.verts) ∧
        φ v = v ∧
        (∀ s : Fin i, φ (F s) = alloc (triEntry d i s.1)) ∧
        (∀ x, StrictAbove B_i F x → x ≠ v →
          ∃ g, IsGadgetVert d g ∧ gadgetRank d g < i * (2 * d) + 1 ∧
            (∀ a b c, g ≠ .w a b c) ∧ φ x = alloc g) ∧
        (∀ x y, Above B_i F x → Above B_i F y → φ x = φ y → x = y) ∧
        (∀ e ∈ B_i.arcs, Above B_i F e.2 →
          (φ e.1, φ e.2) ∈ stretchGadgetArcs v hd child alloc) := by
    intro i hi1 hi2
    induction i with
    | zero => omega
    | succ i' ih =>
      rcases eq_or_lt_of_le hi1 with hEq2 | hgt2
      · -- Base case `i = 2`.
        have hv_nl : v ∉ B.leaves := by
          intro hvl
          have h1 : B.leaves ⊆ {v} := fun ℓ hℓ => by
            have hr : B.Reaches v ℓ := hBr ▸ hB.isDAG.root_reaches hB.isRooted (mem_leaves.mp hℓ).1
            rcases eq_or_ne v ℓ with rfl | hne
            · exact Finset.mem_singleton_self _
            · obtain ⟨q, hvq, _⟩ := (strictReaches_iff_exists_arc_reaches hB.isDAG).mp ⟨hr, hne⟩
              exact absurd hvq ((outDeg_eq_zero_iff.mp (mem_leaves.mp hvl).2) q)
          have := Finset.card_le_card h1
          simp only [Finset.card_singleton] at this; omega
        have hout2 : B.outDeg v = 2 := hB_bin v (hBr ▸ B.root_mem_verts hB.isRooted) hv_nl
        obtain ⟨c₀, c₁, hcne, hcout⟩ := Finset.card_eq_two.mp hout2
        have hvc0 : (v, c₀) ∈ B.arcs := mem_outNeighbors.mp (hcout ▸ Finset.mem_insert_self _ _)
        have hvc1 : (v, c₁) ∈ B.arcs :=
          mem_outNeighbors.mp (hcout ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        let F : Fin (i' + 1) → V := fun s => if s.1 = 0 then c₀ else c₁
        let φ : V → V := fun x =>
          if x = c₀ then alloc (.u 2 1) else if x = c₁ then alloc (.u 2 2) else v
        have hF_inj : Function.Injective F := by
          intro s₁ s₂ hEq
          ext; dsimp only [F] at hEq
          split_ifs at hEq with h1 h2 h3 <;> try omega
          · exact absurd hEq hcne
          · exact absurd hEq.symm hcne
        have hanti : ∀ s₁ s₂ : Fin (i' + 1), s₁ ≠ s₂ → ¬ B.Reaches (F s₁) (F s₂) := by
          intro s₁ s₂ hne hr
          dsimp only [F] at hr
          have hne_val : s₁.1 ≠ s₂.1 := fun h => hne (Fin.ext h)
          split_ifs at hr with h1 h2 h3
          · omega
          · exact hB.disjoint_reaches_of_ne_children hvc0 hvc1 hcne hr
              (reaches_refl (B.snd_mem_verts hvc1))
          · exact hB.disjoint_reaches_of_ne_children hvc1 hvc0 hcne.symm hr
              (reaches_refl (B.snd_mem_verts hvc0))
          · omega
        have hstrict_v : ∀ x, StrictAbove B F x → x = v := by
          rintro x ⟨s, hxF⟩
          have hvFs : (v, F s) ∈ B.arcs := by
            dsimp only [F]; split_ifs <;> [exact hvc0; exact hvc1]
          have hFs_ne : F s ≠ B.root hB.isRooted := fun hr =>
            (inDeg_eq_zero_iff.mp (B.inDeg_root hB.isRooted)) v (hr ▸ hvFs)
          have hxv := (hB.strictReaches_iff_reaches_parent (B.snd_mem_verts hvFs) hFs_ne).mp hxF
          rw [← hB.eq_parent (B.snd_mem_verts hvFs) hFs_ne hvFs] at hxv
          have hrv := hB.isDAG.root_reaches hB.isRooted hxF.reaches.src_mem
          rw [hBr] at hrv
          exact hB.isDAG.antisymm_reaches hxv hrv
        have hvc0_ne : v ≠ c₀ := B.loopless hvc0
        have hvc1_ne : v ≠ c₁ := B.loopless hvc1
        refine ⟨B, F, φ, .refl, hF_inj,
          fun s => by
            dsimp [F]; split_ifs <;> [exact B.snd_mem_verts hvc0; exact B.snd_mem_verts hvc1],
          fun s => by dsimp [F]; split_ifs <;> [exact hvc0_ne.symm; exact hvc1_ne.symm],
          hanti, ?_, fun x hx _ => hx, ?_, ?_, ?_, ?_, ?_⟩
        · intro ℓ hℓ
          have hne : v ≠ ℓ := fun h => hv_nl (h ▸ hℓ)
          have hr : B.Reaches v ℓ := hBr ▸ hB.isDAG.root_reaches hB.isRooted (mem_leaves.mp hℓ).1
          obtain ⟨q, hvq, hqℓ⟩ := (strictReaches_iff_exists_arc_reaches hB.isDAG).mp ⟨hr, hne⟩
          have hq : q ∈ B.outNeighbors v := mem_outNeighbors.mpr hvq
          rw [hcout, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact ⟨⟨0, by omega⟩, by simpa [F] using hqℓ⟩
          · exact ⟨⟨1, by omega⟩, by simpa [F] using hqℓ⟩
        · simp [φ, hvc0_ne, hvc1_ne]
        · intro s
          dsimp only [F, φ, triEntry]
          have h2d : 2 < d := by omega
          have hi2' : i' + 1 = 2 := hEq2.symm
          rcases (by omega : s.1 = 0 ∨ s.1 = 1) with h0 | h1
          · simp [h0, hi2', h2d]
          · simp [h1, hi2', h2d, hcne.symm]
        · intro x hx hxv; exact absurd (hstrict_v x hx) hxv
        · intro x y hx hy hφ
          have hmem : ∀ z, Above B F z → z = v ∨ z = c₀ ∨ z = c₁ := by
            rintro z ⟨s, hzs⟩
            by_cases hEq : z = F s
            · right; dsimp only [F] at hEq
              split_ifs at hEq <;> [exact Or.inl hEq; exact Or.inr hEq]
            · left; exact hstrict_v z ⟨s, hzs, hEq⟩
          have hu21 : IsGadgetVert d (.u 2 1) := by simp [isGadgetVert_u]; omega
          have hu22 : IsGadgetVert d (.u 2 2) := by simp [isGadgetVert_u]; omega
          rcases hmem x hx with rfl | rfl | rfl <;> rcases hmem y hy with rfl | rfl | rfl
          · rfl
          · simp only [φ, hvc0_ne, hvc1_ne, ↓reduceIte] at hφ
            exact absurd hφ.symm (halloc_fresh _ hu21).1
          · simp only [φ, hvc0_ne, hvc1_ne, hcne.symm, ↓reduceIte] at hφ
            exact absurd hφ.symm (halloc_fresh _ hu22).1
          · simp only [φ, hvc0_ne, hvc1_ne, ↓reduceIte] at hφ
            exact absurd hφ (halloc_fresh _ hu21).1
          · rfl
          · simp only [φ, hcne.symm, ↓reduceIte] at hφ
            have := halloc_inj _ _ hu21 hu22 hφ; cases this
          · simp only [φ, hvc0_ne, hvc1_ne, hcne.symm, ↓reduceIte] at hφ
            exact absurd hφ (halloc_fresh _ hu22).1
          · simp only [φ, hcne.symm, ↓reduceIte] at hφ
            have := halloc_inj _ _ hu22 hu21 hφ; cases this
          · rfl
        · intro e he ⟨s, he2⟩
          have he1 : e.1 = v := hstrict_v e.1 ⟨s, hB.isDAG.strictReaches_of_strict_reaches
            (strictReaches_of_arc he) he2⟩
          have hmem : e.2 ∈ B.outNeighbors v := mem_outNeighbors.mpr (he1 ▸ he)
          rw [hcout, Finset.mem_insert, Finset.mem_singleton] at hmem
          rw [mem_stretchGadgetArcs_iff]
          rcases hmem with h0 | h1
          · refine ⟨.inl (), .inl (.u 2 1), trivial, by simp [stretchSucc_root], ?_⟩
            rw [he1, h0]; simp [φ, hvc0_ne, hvc1_ne, mapSrc_inl, mapTgt_inl]
          · refine ⟨.inl (), .inl (.u 2 2), trivial, by simp [stretchSucc_root], ?_⟩
            rw [he1, h1]; simp [φ, hvc0_ne, hvc1_ne, hcne.symm, mapSrc_inl, mapTgt_inl]
      · -- Inductive step `i' → i' + 1` (`2 ≤ i' < d`).
        have hi'_ge2 : 2 ≤ i' := by omega
        have hi'_le : i' ≤ d - 1 := by omega
        obtain ⟨B₀, F₀, φ₀, hsub₀, hF₀_inj, hF₀_mem, hF₀_nev, hF₀_anti, hF₀_cov, hF₀_below,
          hφ₀v, hφ₀F, hφ₀_strict, hφ₀_inj, hφ₀_arcs⟩ := ih hi'_ge2 (by omega)
        -- Pass A: advance interior slots `0 < s < i' - 1` from `triEntry d i' s` to `triExit i' s`.
        have hpassA : ∀ (k : ℕ) (hk : k ≤ i'),
            let tgt : Fin i' → GadgetVert := fun s =>
              if s.1 < k then triExit i' s.1 else triEntry d i' s.1
            ∃ (B₁ : FinDigraph V) (φ₁ : V → V),
              IsSubdivisionOf B₁ B₀ ∧
              (∀ s, F₀ s ∈ B₁.verts) ∧
              (∀ s₁ s₂, s₁ ≠ s₂ → ¬ B₁.Reaches (F₀ s₁) (F₀ s₂)) ∧
              (∀ ℓ ∈ B.leaves, ∃ s, B₁.Reaches (F₀ s) ℓ) ∧
              (∀ x ∈ B₁.verts, (∃ s, B₁.Reaches (F₀ s) x) → x ∈ B.verts) ∧
              φ₁ v = v ∧
              (∀ s, φ₁ (F₀ s) = alloc (tgt s)) ∧
              (∀ x, StrictAbove B₁ F₀ x → x ≠ v →
                ∃ g, IsGadgetVert d g ∧
                  (gadgetRank d g < i' * (2 * d) + 1 ∨
                    ∃ j, 1 < j ∧ j < i' ∧ j - 1 < k ∧ g = .u i' j) ∧
                  (∀ a b c, g ≠ .w a b c) ∧ φ₁ x = alloc g) ∧
              (∀ x y, Above B₁ F₀ x → Above B₁ F₀ y → φ₁ x = φ₁ y → x = y) ∧
              (∀ e ∈ B₁.arcs, Above B₁ F₀ e.2 →
                (φ₁ e.1, φ₁ e.2) ∈ stretchGadgetArcs v hd child alloc) := by
          intro k hk
          induction k with
          | zero =>
            refine ⟨B₀, φ₀, .refl, hF₀_mem, hF₀_anti, hF₀_cov, hF₀_below, hφ₀v,
              fun s => by simpa using hφ₀F s, fun x hx hxv => ?_, hφ₀_inj, hφ₀_arcs⟩
            obtain ⟨g, hg, hlt, hnw, hφ⟩ := hφ₀_strict x hx hxv
            exact ⟨g, hg, Or.inl hlt, hnw, hφ⟩
          | succ k' ihA =>
            obtain ⟨B₁, φ₁, hsub₁, hF₁_mem, hF₁_anti, hF₁_cov, hF₁_below, hφ₁v, hφ₁F,
              hφ₁_strict, hφ₁_inj, hφ₁_arcs⟩ := ihA (Nat.le_of_succ_le hk)
            let s₀ : Fin i' := ⟨k', by omega⟩
            let tgt1 : Fin i' → GadgetVert := fun s =>
              if s.1 < k' then triExit i' s.1 else triEntry d i' s.1
            let tgt2 : Fin i' → GadgetVert := fun s =>
              if s.1 < k' + 1 then triExit i' s.1 else triEntry d i' s.1
            by_cases hmid : 0 < k' ∧ k' < i' - 1
            · have htgt1_s0 : tgt1 s₀ = .u i' (k' + 1) := by
                simp [tgt1, s₀, triEntry, show i' < d by omega]
              have hval1 : ∀ s, IsGadgetVert d (tgt1 s) := fun s => by
                dsimp only [tgt1]; split_ifs
                · exact triExit_valid hd hi'_ge2 hi'_le s.2
                · exact triEntry_valid hd hi'_ge2 (by omega) s.2
              have hnew_fresh : ∀ x, Above B₁ F₀ x → x ≠ F₀ s₀ →
                  φ₁ x ≠ alloc (triExit i' k') := by
                intro x ⟨s, hxs⟩ hne hEq
                by_cases hxv : x = v
                · subst hxv; rw [hφ₁v] at hEq
                  exact (halloc_fresh _ (triExit_valid hd hi'_ge2 hi'_le (by omega))).1 hEq.symm
                · by_cases hxF : x = F₀ s
                  · subst hxF
                    have hss : s ≠ s₀ := fun h => hne (h ▸ rfl)
                    rw [hφ₁F s] at hEq
                    have hgEq := halloc_inj _ _ (hval1 s)
                      (triExit_valid hd hi'_ge2 hi'_le (by omega)) hEq
                    dsimp only [tgt1, triExit, triEntry] at hgEq
                    have h1 : i' < d := by omega
                    have h2 : ¬ (k' = 0 ∨ k' = i' - 1) := by omega
                    simp only [h1, h2, ↓reduceIte] at hgEq
                    by_cases hlt : s.1 < k'
                    · simp only [hlt, ↓reduceIte] at hgEq
                      by_cases hend : s.1 = 0 ∨ s.1 = i' - 1
                      · simp only [hend, ↓reduceIte] at hgEq; cases hgEq
                      · simp only [hend, ↓reduceIte] at hgEq; cases hgEq; omega
                    · simp only [hlt, ↓reduceIte] at hgEq; cases hgEq
                  · obtain ⟨g, hg, hrank, _, hφx⟩ := hφ₁_strict x ⟨s, hxs, hxF⟩ hxv
                    rw [hφx] at hEq
                    have hgEq := halloc_inj _ _ hg
                      (triExit_valid hd hi'_ge2 hi'_le (by omega)) hEq
                    subst hgEq
                    have h2 : ¬ (k' = 0 ∨ k' = i' - 1) := by omega
                    rcases hrank with hlt | ⟨j, _, _, _, hEq'⟩
                    · simp only [triExit, h2, ↓reduceIte, gadgetRank_u'] at hlt; nlinarith
                    · simp only [triExit, h2, ↓reduceIte] at hEq'; cases hEq'
              have hstepA := advance_one_frontier_slot hd halloc_fresh halloc_inj hB hBr
                (hsub₁.trans hsub₀) hF₁_mem hF₀_nev hF₁_anti hF₁_below hval1 hφ₁v hφ₁F
                (fun x hx hxv => by
                  obtain ⟨g, hg, _, hnw, hφ⟩ := hφ₁_strict x hx hxv
                  exact ⟨g, hg, hnw, hφ⟩)
                hφ₁_inj hφ₁_arcs s₀ (triExit i' k') (triExit_valid hd hi'_ge2 hi'_le (by omega))
                (by
                  have h1 : tgt1 s₀ = triEntry d i' k' := by simp [tgt1, s₀]
                  rw [h1]; exact triEntry_to_exit hd hi'_ge2 hi'_le hmid.1 hmid.2)
                (by rw [htgt1_s0]; intro _ _ _ h; cases h) hnew_fresh
              obtain ⟨B₂, φ₂, hsub₂, hF₂_mem, hF₂_anti, hF₂_cov', hF₂_below, hφ₂v, hφ₂F,
                hφ₂_strict, hφ₂_inj, hφ₂_arcs⟩ := hstepA
              refine ⟨B₂, φ₂, hsub₂.trans hsub₁, hF₂_mem, hF₂_anti,
                fun ℓ hℓ => hF₂_cov' ℓ hℓ (hF₁_cov ℓ hℓ), hF₂_below, hφ₂v, ?_, ?_,
                hφ₂_inj, hφ₂_arcs⟩
              · intro s
                rw [hφ₂F s]; congr 1
                dsimp only [tgt1, tgt2, s₀]
                by_cases h1 : s = ⟨k', by omega⟩
                · subst h1; simp
                · have hne : s.1 ≠ k' := fun h => h1 (Fin.ext h)
                  have hiff : s.1 < k' + 1 ↔ s.1 < k' := by omega
                  simp [h1, hiff]
              · intro x hx hxv
                obtain ⟨g, hg, hnw, hφx, rfl | ⟨y, hy, hyv, hφy⟩⟩ := hφ₂_strict x hx hxv
                · refine ⟨tgt1 s₀, hg, Or.inr ⟨k' + 1, by omega, by omega, by omega, htgt1_s0⟩,
                    hnw, hφx⟩
                · obtain ⟨g', hg', hrank', _, hφy'⟩ := hφ₁_strict y hy hyv
                  have hgEq := halloc_inj _ _ hg hg' (hφy.symm.trans hφy')
                  subst hgEq
                  refine ⟨g, hg, ?_, hnw, hφx⟩
                  rcases hrank' with h1 | ⟨j, hj1, hj2, hj3, rfl⟩
                  · exact Or.inl h1
                  · exact Or.inr ⟨j, hj1, hj2, by omega, rfl⟩
            · -- At `k' = 0` or `k' = i' - 1`, `triExit = triEntry`, so no step needed!
              have hEq_tgt : tgt2 = tgt1 := by
                funext s
                dsimp only [tgt1, tgt2]
                by_cases hsk : s.1 = k'
                · have h1 : s.1 < k' + 1 := by omega
                  have h2 : ¬ s.1 < k' := by omega
                  simp only [h1, h2, ↓reduceIte]
                  rw [hsk]
                  have hlt : i' < d := by omega
                  have hor : k' = 0 ∨ k' = i' - 1 := by omega
                  simp [triExit, triEntry, hlt, hor]
                · have hiff : s.1 < k' + 1 ↔ s.1 < k' := by omega
                  simp [hiff]
              refine ⟨B₁, φ₁, hsub₁, hF₁_mem, hF₁_anti, hF₁_cov, hF₁_below, hφ₁v,
                fun s => by change φ₁ (F₀ s) = alloc (tgt2 s); rw [hEq_tgt]; exact hφ₁F s,
                fun x hx hxv => ?_, hφ₁_inj, hφ₁_arcs⟩
              obtain ⟨g, hg, hrank, hnw, hφ⟩ := hφ₁_strict x hx hxv
              refine ⟨g, hg, ?_, hnw, hφ⟩
              rcases hrank with h1 | ⟨j, hj1, hj2, hj3, rfl⟩
              · exact Or.inl h1
              · exact Or.inr ⟨j, hj1, hj2, by omega, rfl⟩
        obtain ⟨B₁, φ₁, hsub₁, hF₁_mem, hF₁_anti, hF₁_cov, hF₁_below, hφ₁v, hφ₁F,
          hφ₁_strict, hφ₁_inj, hφ₁_arcs⟩ := hpassA i' le_rfl
        have hφ₁F' : ∀ s : Fin i', φ₁ (F₀ s) = alloc (triExit i' s.1) := fun s => by
          simpa [s.2] using hφ₁F s
        -- Pick a non-leaf frontier vertex `F₀ m` (`i' < d = B.leaves.card`, so one exists!).
        have hex_nl : ∃ m : Fin i', F₀ m ∉ B.leaves := by
          by_contra hall
          push Not at hall
          have hsub_L : B.leaves ⊆ Finset.univ.image F₀ := by
            intro ℓ hℓ
            obtain ⟨s, hsℓ⟩ := hF₁_cov ℓ hℓ
            have hB₁_ot := ((hsub₁.trans hsub₀).isOutTree hB).1
            have hB₁_L := ((hsub₁.trans hsub₀).isOutTree hB).2.1
            have hFs_L : F₀ s ∈ B₁.leaves := hB₁_L.symm ▸ hall s
            rcases eq_or_ne (F₀ s) ℓ with rfl | hne
            · exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
            · obtain ⟨q, hq, _⟩ := (strictReaches_iff_exists_arc_reaches hB₁_ot.isDAG).mp ⟨hsℓ, hne⟩
              exact absurd hq ((outDeg_eq_zero_iff.mp (mem_leaves.mp hFs_L).2) q)
          have hle := Finset.card_le_card hsub_L
          have hle2 := Finset.card_image_le (f := F₀) (s := Finset.univ)
          rw [Finset.card_fin] at hle2
          omega
        obtain ⟨m, hm_nl⟩ := hex_nl
        -- Pass B: advance all `s ≠ m` from `triExit i' s` to `triEntry d (i' + 1) (shift s)`.
        let shift : Fin i' → ℕ := fun s => if s.1 < m.1 then s.1 else s.1 + 1
        have hpassB : ∀ (k : ℕ) (hk : k ≤ i'),
            let tgt : Fin i' → GadgetVert := fun s =>
              if s.1 < k ∧ s ≠ m then triEntry d (i' + 1) (shift s) else triExit i' s.1
            ∃ (B₂ : FinDigraph V) (φ₂ : V → V),
              IsSubdivisionOf B₂ B₁ ∧
              (∀ s, F₀ s ∈ B₂.verts) ∧
              (∀ s₁ s₂, s₁ ≠ s₂ → ¬ B₂.Reaches (F₀ s₁) (F₀ s₂)) ∧
              (∀ ℓ ∈ B.leaves, ∃ s, B₂.Reaches (F₀ s) ℓ) ∧
              (∀ x ∈ B₂.verts, (∃ s, B₂.Reaches (F₀ s) x) → x ∈ B.verts) ∧
              φ₂ v = v ∧
              (∀ s, φ₂ (F₀ s) = alloc (tgt s)) ∧
              (∀ x, StrictAbove B₂ F₀ x → x ≠ v →
                ∃ g, IsGadgetVert d g ∧ gadgetRank d g < (i' + 1) * (2 * d) + 1 ∧
                  (∀ a b c, g ≠ .w a b c) ∧ φ₂ x = alloc g) ∧
              (∀ x y, Above B₂ F₀ x → Above B₂ F₀ y → φ₂ x = φ₂ y → x = y) ∧
              (∀ e ∈ B₂.arcs, Above B₂ F₀ e.2 →
                (φ₂ e.1, φ₂ e.2) ∈ stretchGadgetArcs v hd child alloc) := by
          intro k hk
          induction k with
          | zero =>
            refine ⟨B₁, φ₁, .refl, hF₁_mem, hF₁_anti, hF₁_cov, hF₁_below, hφ₁v,
              fun s => by simpa using hφ₁F' s, fun x hx hxv => ?_, hφ₁_inj, hφ₁_arcs⟩
            obtain ⟨g, hg, hrank, hnw, hφ⟩ := hφ₁_strict x hx hxv
            refine ⟨g, hg, ?_, hnw, hφ⟩
            rcases hrank with h1 | ⟨j, _, hj2, _, rfl⟩
            · nlinarith
            · simp only [gadgetRank_u]; nlinarith
          | succ k' ihB =>
            obtain ⟨B₂, φ₂, hsub₂, hF₂_mem, hF₂_anti, hF₂_cov, hF₂_below, hφ₂v, hφ₂F,
              hφ₂_strict, hφ₂_inj, hφ₂_arcs⟩ := ihB (Nat.le_of_succ_le hk)
            let s₀ : Fin i' := ⟨k', by omega⟩
            let tgt1 : Fin i' → GadgetVert := fun s =>
              if s.1 < k' ∧ s ≠ m then triEntry d (i' + 1) (shift s) else triExit i' s.1
            let tgt2 : Fin i' → GadgetVert := fun s =>
              if s.1 < k' + 1 ∧ s ≠ m then triEntry d (i' + 1) (shift s) else triExit i' s.1
            by_cases hsm : s₀ = m
            · have hEq_tgt : tgt2 = tgt1 := by
                funext s; dsimp only [tgt1, tgt2]
                by_cases h1 : s = m
                · simp [h1]
                · have hne : s.1 ≠ k' := fun h => h1 (by rw [← hsm]; exact Fin.ext h)
                  have hiff : s.1 < k' + 1 ↔ s.1 < k' := by omega
                  simp [h1, hiff]
              exact ⟨B₂, φ₂, hsub₂, hF₂_mem, hF₂_anti, hF₂_cov, hF₂_below, hφ₂v,
                fun s => by change φ₂ (F₀ s) = alloc (tgt2 s); rw [hEq_tgt]; exact hφ₂F s,
                hφ₂_strict, hφ₂_inj, hφ₂_arcs⟩
            · have hval1 : ∀ s, IsGadgetVert d (tgt1 s) := fun s => by
                dsimp only [tgt1]; split_ifs
                · exact triEntry_valid hd (by omega) hi2 (by dsimp [shift]; split_ifs <;> omega)
                · exact triExit_valid hd hi'_ge2 hi'_le s.2
              have hg_new_val : IsGadgetVert d (triEntry d (i' + 1) (shift s₀)) :=
                triEntry_valid hd (by omega) hi2 (by dsimp [shift]; split_ifs <;> omega)
              have hg_arc : Sum.inl (triEntry d (i' + 1) (shift s₀)) ∈
                  stretchSucc d hd (.inr (tgt1 s₀)) := by
                have h1 : tgt1 s₀ = triExit i' k' := by simp [tgt1, s₀]
                rw [h1]
                dsimp only [shift, s₀]
                split_ifs
                · exact triExit_to_left hd hi'_ge2 hi'_le (by omega)
                · exact triExit_to_right hd hi'_ge2 hi'_le (by omega)
              have hg_old_notW : ∀ a b c, tgt1 s₀ ≠ .w a b c := by
                have h1 : tgt1 s₀ = triExit i' k' := by simp [tgt1, s₀]
                rw [h1]; unfold triExit; split_ifs <;> (intro _ _ _ h; cases h)
              have hrank_new : (i' + 1) * (2 * d) + 1 ≤
                  gadgetRank d (triEntry d (i' + 1) (shift s₀)) :=
                gadgetRank_lt_triEntry hd (by omega) hi2 (by dsimp [shift]; split_ifs <;> omega)
              have hnew_fresh : ∀ x, Above B₂ F₀ x → x ≠ F₀ s₀ →
                  φ₂ x ≠ alloc (triEntry d (i' + 1) (shift s₀)) := by
                intro x ⟨s, hxs⟩ hne hEq
                by_cases hxv : x = v
                · subst hxv; rw [hφ₂v] at hEq
                  exact (halloc_fresh _ hg_new_val).1 hEq.symm
                · by_cases hxF : x = F₀ s
                  · subst hxF
                    have hss : s ≠ s₀ := fun h => hne (h ▸ rfl)
                    rw [hφ₂F s] at hEq
                    have hgEq := halloc_inj _ _ (hval1 s) hg_new_val hEq
                    dsimp only [tgt1] at hgEq
                    split_ifs at hgEq with hc
                    · have hsh := triEntry_inj hd (by omega) hi2
                        (by dsimp [shift]; split_ifs <;> omega)
                        (by dsimp [shift]; split_ifs <;> omega) hgEq
                      dsimp only [shift] at hsh
                      split_ifs at hsh <;> exact hss (Fin.ext (by omega))
                    · have hlt_old : gadgetRank d (triExit i' s.1) < (i' + 1) * (2 * d) + 1 := by
                        have := s.2
                        have := Nat.add_one_mul i' (2 * d)
                        unfold triExit
                        split_ifs <;> (simp only [gadgetRank_u, gadgetRank_u']; omega)
                      rw [hgEq] at hlt_old; omega
                  · obtain ⟨g, hg, hlt, _, hφx⟩ := hφ₂_strict x ⟨s, hxs, hxF⟩ hxv
                    rw [hφx] at hEq
                    have hgEq := halloc_inj _ _ hg hg_new_val hEq
                    rw [hgEq] at hlt; omega
              have hstepB := advance_one_frontier_slot hd halloc_fresh halloc_inj hB hBr
                (hsub₂.trans (hsub₁.trans hsub₀)) hF₂_mem hF₀_nev hF₂_anti hF₂_below hval1 hφ₂v hφ₂F
                (fun x hx hxv => by
                  obtain ⟨g, hg, _, hnw, hφ⟩ := hφ₂_strict x hx hxv
                  exact ⟨g, hg, hnw, hφ⟩)
                hφ₂_inj hφ₂_arcs s₀ (triEntry d (i' + 1) (shift s₀)) hg_new_val hg_arc
                hg_old_notW hnew_fresh
              obtain ⟨B₃, φ₃, hsub₃, hF₃_mem, hF₃_anti, hF₃_cov', hF₃_below, hφ₃v, hφ₃F,
                hφ₃_strict, hφ₃_inj, hφ₃_arcs⟩ := hstepB
              refine ⟨B₃, φ₃, hsub₃.trans hsub₂, hF₃_mem, hF₃_anti,
                fun ℓ hℓ => hF₃_cov' ℓ hℓ (hF₂_cov ℓ hℓ), hF₃_below, hφ₃v, ?_, ?_,
                hφ₃_inj, hφ₃_arcs⟩
              · intro s
                rw [hφ₃F s]; congr 1
                dsimp only [tgt1, tgt2]
                by_cases h1 : s = s₀
                · subst h1; simp [s₀, hsm]
                · have hne : s.1 ≠ k' := fun h => h1 (Fin.ext h)
                  have hiff : s.1 < k' + 1 ↔ s.1 < k' := by omega
                  simp [h1, hiff]
              · intro x hx hxv
                obtain ⟨g, hg, hnw, hφx, rfl | ⟨y, hy, hyv, hφy⟩⟩ := hφ₃_strict x hx hxv
                · refine ⟨tgt1 s₀, hg, ?_, hnw, hφx⟩
                  have h1 : tgt1 s₀ = triExit i' k' := by simp [tgt1, s₀]
                  rw [h1]; unfold triExit
                  split_ifs <;> (simp only [gadgetRank_u, gadgetRank_u']; nlinarith)
                · obtain ⟨g', hg', hlt', _, hφy'⟩ := hφ₂_strict y hy hyv
                  have hgEq := halloc_inj _ _ hg hg' (hφy.symm.trans hφy')
                  subst hgEq
                  exact ⟨g, hg, hlt', hnw, hφx⟩
        obtain ⟨B₂, φ₂, hsub₂, hF₂_mem, hF₂_anti, hF₂_cov, hF₂_below, hφ₂v, hφ₂F,
          hφ₂_strict, hφ₂_inj, hφ₂_arcs⟩ := hpassB i' le_rfl
        have hsub_all : IsSubdivisionOf B₂ B := hsub₂.trans (hsub₁.trans hsub₀)
        obtain ⟨hB₂_ot, hB₂_L, hB₂_root⟩ := hsub_all.isOutTree hB
        -- Now expand `F₀ m` into its 2 children `a₀, a₁` in `B₂`!
        have hm_in_B : F₀ m ∈ B.verts := hF₂_below (F₀ m) (hF₂_mem m) ⟨m, reaches_refl (hF₂_mem m)⟩
        have hm_out2 : B₂.outDeg (F₀ m) = 2 := by
          have hdeg_pres : ∀ {P Q : FinDigraph V}, IsSubdivisionOf Q P →
              ∀ y ∈ P.verts, Q.outDeg y = P.outDeg y := by
            intro P Q h
            induction h with
            | refl => intro _ _; rfl
            | @tail C _ h1 hstep ih' =>
              intro y hy
              obtain ⟨u, w, z, huw, hz, hvc, hac⟩ := hstep
              have hyC : y ∈ C.verts := by
                clear ih' u w z huw hz hvc hac
                induction h1 with
                | refl => exact hy
                | tail _ hs' ih'' =>
                  obtain ⟨_, _, _, _, _, hqv, _⟩ := hs'
                  exact hqv ▸ Finset.mem_insert_of_mem ih''
              exact (IsSubdivStep.degrees huw hz hvc hac).2.2.1 y hyC |>.2.trans (ih' y hy)
          exact (hdeg_pres hsub_all (F₀ m) hm_in_B).trans (hB_bin (F₀ m) hm_in_B hm_nl)
        obtain ⟨a₀, a₁, hane, haout⟩ := Finset.card_eq_two.mp hm_out2
        have hma0 : (F₀ m, a₀) ∈ B₂.arcs := mem_outNeighbors.mp (haout ▸ Finset.mem_insert_self _ _)
        have hma1 : (F₀ m, a₁) ∈ B₂.arcs :=
          mem_outNeighbors.mp (haout ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        let F_new : Fin (i' + 1) → V := fun s =>
          if h1 : s.1 < m.1 then F₀ ⟨s.1, by omega⟩
          else if h2 : s.1 = m.1 then a₀
          else if h3 : s.1 = m.1 + 1 then a₁
          else F₀ ⟨s.1 - 1, by omega⟩
        let φ_new : V → V := fun x =>
          if x = a₀ then alloc (triEntry d (i' + 1) m.1)
          else if x = a₁ then alloc (triEntry d (i' + 1) (m.1 + 1))
          else φ₂ x
        have ha_not_above : ∀ a, (F₀ m, a) ∈ B₂.arcs → ¬ Above B₂ F₀ a := by
          intro a hma ⟨s, has⟩
          have hst : B₂.StrictReaches (F₀ m) (F₀ s) :=
            hB₂_ot.isDAG.strictReaches_of_strict_reaches (strictReaches_of_arc hma) has
          by_cases hsm : s = m
          · subst hsm; exact hst.ne rfl
          · exact hF₂_anti m s (Ne.symm hsm) hst.reaches
        have ha0_nev : a₀ ≠ v := fun h =>
          ha_not_above a₀ hma0 ⟨m, by
            rw [h, ← hBr, ← (hB₂_root hB₂_ot.isRooted).1]
            exact hB₂_ot.isDAG.root_reaches hB₂_ot.isRooted (hF₂_mem m)⟩
        have ha1_nev : a₁ ≠ v := fun h =>
          ha_not_above a₁ hma1 ⟨m, by
            rw [h, ← hBr, ← (hB₂_root hB₂_ot.isRooted).1]
            exact hB₂_ot.isDAG.root_reaches hB₂_ot.isRooted (hF₂_mem m)⟩
        have hAbove_new : ∀ x, Above B₂ F_new x ↔ x = a₀ ∨ x = a₁ ∨ Above B₂ F₀ x := by
          intro x
          constructor
          · rintro ⟨s, hxs⟩
            dsimp only [F_new] at hxs
            split_ifs at hxs with h1 h2 h3
            · exact Or.inr (Or.inr ⟨⟨s.1, by omega⟩, hxs⟩)
            · by_cases hx0 : x = a₀
              · exact Or.inl hx0
              · have ha0_nr : a₀ ≠ B₂.root hB₂_ot.isRooted := fun hr =>
                  (inDeg_eq_zero_iff.mp (B₂.inDeg_root hB₂_ot.isRooted)) (F₀ m) (hr ▸ hma0)
                have hxm := (hB₂_ot.strictReaches_iff_reaches_parent
                  (B₂.snd_mem_verts hma0) ha0_nr).mp ⟨hxs, hx0⟩
                rw [← hB₂_ot.eq_parent (B₂.snd_mem_verts hma0) ha0_nr hma0] at hxm
                exact Or.inr (Or.inr ⟨m, hxm⟩)
            · by_cases hx1 : x = a₁
              · exact Or.inr (Or.inl hx1)
              · have ha1_nr : a₁ ≠ B₂.root hB₂_ot.isRooted := fun hr =>
                  (inDeg_eq_zero_iff.mp (B₂.inDeg_root hB₂_ot.isRooted)) (F₀ m) (hr ▸ hma1)
                have hxm := (hB₂_ot.strictReaches_iff_reaches_parent
                  (B₂.snd_mem_verts hma1) ha1_nr).mp ⟨hxs, hx1⟩
                rw [← hB₂_ot.eq_parent (B₂.snd_mem_verts hma1) ha1_nr hma1] at hxm
                exact Or.inr (Or.inr ⟨m, hxm⟩)
            · exact Or.inr (Or.inr ⟨⟨s.1 - 1, by omega⟩, hxs⟩)
          · rintro (rfl | rfl | ⟨s, hxs⟩)
            · exact ⟨⟨m.1, by omega⟩, by simp [F_new, reaches_refl (B₂.snd_mem_verts hma0)]⟩
            · refine ⟨⟨m.1 + 1, by omega⟩, ?_⟩
              have h1 : ¬ m.1 + 1 < m.1 := by omega
              simp [F_new, h1, reaches_refl (B₂.snd_mem_verts hma1)]
            · by_cases hsm : s = m
              · subst s
                exact ⟨⟨m.1, by omega⟩, by
                  simp only [F_new, lt_irrefl, ↓reduceDIte]
                  exact reaches_trans hxs (reaches_of_arc hma0)⟩
              · refine ⟨⟨shift s, by dsimp [shift]; split_ifs <;> omega⟩, ?_⟩
                dsimp only [F_new, shift]
                by_cases hslt : s.1 < m.1
                · simp only [hslt, ↓reduceIte, ↓reduceDIte]; exact hxs
                · have h1 : ¬ s.1 + 1 < m.1 := by omega
                  have h2 : ¬ s.1 + 1 = m.1 := by omega
                  have h3 : ¬ s.1 + 1 = m.1 + 1 := fun h => hsm (Fin.ext (by omega))
                  simp only [hslt, ↓reduceIte, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel]
                  exact hxs
        have hStrict_new : ∀ x, StrictAbove B₂ F_new x ↔ Above B₂ F₀ x ∧
            ∀ s, s ≠ m → x ≠ F₀ s := by
          intro x
          constructor
          · rintro ⟨s, hxs⟩
            have hx_ab := (hAbove_new x).mp ⟨s, hxs.reaches⟩
            have hx_not_a0 : x ≠ a₀ := by
              intro hxa; subst x
              dsimp only [F_new] at hxs
              split_ifs at hxs with h1 h2 h3
              · exact ha_not_above a₀ hma0 ⟨⟨s.1, by omega⟩, hxs.reaches⟩
              · exact hxs.ne rfl
              · exact hB₂_ot.disjoint_reaches_of_ne_children hma0 hma1 hane
                  hxs.reaches (reaches_refl (B₂.snd_mem_verts hma1))
              · exact ha_not_above a₀ hma0 ⟨⟨s.1 - 1, by omega⟩, hxs.reaches⟩
            have hx_not_a1 : x ≠ a₁ := by
              intro hxa; subst x
              dsimp only [F_new] at hxs
              split_ifs at hxs with h1 h2 h3
              · exact ha_not_above a₁ hma1 ⟨⟨s.1, by omega⟩, hxs.reaches⟩
              · exact hB₂_ot.disjoint_reaches_of_ne_children hma1 hma0 hane.symm
                  hxs.reaches (reaches_refl (B₂.snd_mem_verts hma0))
              · exact hxs.ne rfl
              · exact ha_not_above a₁ hma1 ⟨⟨s.1 - 1, by omega⟩, hxs.reaches⟩
            have hx_ab0 : Above B₂ F₀ x := (hx_ab.resolve_left hx_not_a0).resolve_left hx_not_a1
            refine ⟨hx_ab0, fun s' hs'm hEq => ?_⟩
            subst hEq
            dsimp only [F_new] at hxs
            split_ifs at hxs with h1 h2 h3
            · by_cases hEq' : s' = ⟨s.1, by omega⟩
              · subst hEq'; exact hxs.ne rfl
              · exact hF₂_anti s' ⟨s.1, by omega⟩ hEq' hxs.reaches
            · have ha0_nr : a₀ ≠ B₂.root hB₂_ot.isRooted := fun hr =>
                (inDeg_eq_zero_iff.mp (B₂.inDeg_root hB₂_ot.isRooted)) (F₀ m) (hr ▸ hma0)
              have hxm := (hB₂_ot.strictReaches_iff_reaches_parent
                (B₂.snd_mem_verts hma0) ha0_nr).mp hxs
              rw [← hB₂_ot.eq_parent (B₂.snd_mem_verts hma0) ha0_nr hma0] at hxm
              exact hF₂_anti s' m hs'm hxm
            · have ha1_nr : a₁ ≠ B₂.root hB₂_ot.isRooted := fun hr =>
                (inDeg_eq_zero_iff.mp (B₂.inDeg_root hB₂_ot.isRooted)) (F₀ m) (hr ▸ hma1)
              have hxm := (hB₂_ot.strictReaches_iff_reaches_parent
                (B₂.snd_mem_verts hma1) ha1_nr).mp hxs
              rw [← hB₂_ot.eq_parent (B₂.snd_mem_verts hma1) ha1_nr hma1] at hxm
              exact hF₂_anti s' m hs'm hxm
            · by_cases hEq' : s' = ⟨s.1 - 1, by omega⟩
              · subst hEq'; exact hxs.ne rfl
              · exact hF₂_anti s' ⟨s.1 - 1, by omega⟩ hEq' hxs.reaches
          · rintro ⟨⟨s, hxs⟩, hne⟩
            by_cases hsm : s = m
            · subst s
              refine ⟨⟨m.1, by omega⟩, ?_⟩
              simp only [F_new, lt_irrefl, ↓reduceDIte]
              exact hB₂_ot.isDAG.strictReaches_of_reaches_strict hxs (strictReaches_of_arc hma0)
            · have hF_sh : F_new ⟨shift s, by dsimp [shift]; split_ifs <;> omega⟩ = F₀ s := by
                dsimp only [F_new, shift]
                by_cases hslt : s.1 < m.1
                · simp only [hslt, ↓reduceIte, ↓reduceDIte]
                · have h1 : ¬ s.1 + 1 < m.1 := by omega
                  have h2 : ¬ s.1 + 1 = m.1 := by omega
                  have h3 : ¬ s.1 + 1 = m.1 + 1 := fun h => hsm (Fin.ext (by omega))
                  simp only [hslt, ↓reduceIte, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel]
              exact ⟨⟨shift s, by dsimp [shift]; split_ifs <;> omega⟩,
                hF_sh.symm ▸ hxs, hF_sh.symm ▸ hne s hsm⟩
        have hF_new_cases : ∀ s : Fin (i' + 1),
            (∃ t : Fin i', t ≠ m ∧ F_new s = F₀ t ∧
              ((t.1 < m.1 ∧ s.1 = t.1) ∨ (m.1 < t.1 ∧ s.1 = t.1 + 1))) ∨
            (s.1 = m.1 ∧ F_new s = a₀) ∨
            (s.1 = m.1 + 1 ∧ F_new s = a₁) := by
          intro s
          dsimp only [F_new]
          by_cases h1 : s.1 < m.1
          · simp only [h1, ↓reduceDIte]
            exact Or.inl ⟨⟨s.1, by omega⟩, fun h => by
              have hv := congrArg Fin.val h; dsimp only at hv; omega,
              rfl, Or.inl ⟨h1, rfl⟩⟩
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : s.1 = m.1
            · exact Or.inr (Or.inl ⟨h2, by simp [h2]⟩)
            · simp only [h2, ↓reduceDIte]
              by_cases h3 : s.1 = m.1 + 1
              · exact Or.inr (Or.inr ⟨h3, by simp [h3]⟩)
              · simp only [h3, ↓reduceDIte]
                exact Or.inl ⟨⟨s.1 - 1, by omega⟩, fun h => by
                  have hv := congrArg Fin.val h; dsimp only at hv; omega,
                  rfl, Or.inr ⟨show m.1 < s.1 - 1 by omega, show s.1 = (s.1 - 1) + 1 by omega⟩⟩
        have hF_not_reaches_child : ∀ (t : Fin i') (a : V), t ≠ m → (F₀ m, a) ∈ B₂.arcs →
            ¬ B₂.Reaches (F₀ t) a := by
          intro t a htm hma hr
          have hst : B₂.StrictReaches (F₀ t) a :=
            ⟨hr, fun h => ha_not_above a hma ⟨t, by rw [← h]; exact reaches_refl (hF₂_mem t)⟩⟩
          have ha_nr : a ≠ B₂.root hB₂_ot.isRooted := fun hr' =>
            (inDeg_eq_zero_iff.mp (B₂.inDeg_root hB₂_ot.isRooted)) (F₀ m) (hr' ▸ hma)
          have hxm := (hB₂_ot.strictReaches_iff_reaches_parent (B₂.snd_mem_verts hma) ha_nr).mp hst
          rw [← hB₂_ot.eq_parent (B₂.snd_mem_verts hma) ha_nr hma] at hxm
          exact hF₂_anti t m htm hxm
        have hF_new_anti : ∀ s₁ s₂ : Fin (i' + 1), s₁ ≠ s₂ →
            ¬ B₂.Reaches (F_new s₁) (F_new s₂) := by
          intro s₁ s₂ hne hr
          have hne_v : s₁.1 ≠ s₂.1 := fun h => hne (Fin.ext h)
          rcases hF_new_cases s₁ with ⟨t₁, ht₁m, hE1, hs1⟩ | ⟨hs1, hE1⟩ | ⟨hs1, hE1⟩ <;>
            rcases hF_new_cases s₂ with ⟨t₂, ht₂m, hE2, hs2⟩ | ⟨hs2, hE2⟩ | ⟨hs2, hE2⟩
          · rw [hE1, hE2] at hr
            have htne : t₁ ≠ t₂ := by
              intro hEq; subst t₂
              rcases hs1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
                rcases hs2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> omega
            exact hF₂_anti t₁ t₂ htne hr
          · rw [hE1, hE2] at hr; exact hF_not_reaches_child t₁ a₀ ht₁m hma0 hr
          · rw [hE1, hE2] at hr; exact hF_not_reaches_child t₁ a₁ ht₁m hma1 hr
          · rw [hE1, hE2] at hr; exact ha_not_above a₀ hma0 ⟨t₂, hr⟩
          · exact hne_v (hs1.trans hs2.symm)
          · rw [hE1, hE2] at hr
            exact hB₂_ot.disjoint_reaches_of_ne_children hma0 hma1 hane
              hr (reaches_refl (B₂.snd_mem_verts hma1))
          · rw [hE1, hE2] at hr; exact ha_not_above a₁ hma1 ⟨t₂, hr⟩
          · rw [hE1, hE2] at hr
            exact hB₂_ot.disjoint_reaches_of_ne_children hma1 hma0 hane.symm
              hr (reaches_refl (B₂.snd_mem_verts hma0))
          · exact hne_v (hs1.trans hs2.symm)
        have hF_new_mem : ∀ s : Fin (i' + 1), F_new s ∈ B₂.verts := fun s => by
          dsimp only [F_new]; split_ifs
          · exact hF₂_mem _
          · exact B₂.snd_mem_verts hma0
          · exact B₂.snd_mem_verts hma1
          · exact hF₂_mem _
        have hF_new_inj : Function.Injective F_new := fun s₁ s₂ hEq => by
          by_contra hne
          exact hF_new_anti s₁ s₂ hne (by rw [hEq]; exact reaches_refl (hF_new_mem s₂))
        have hφ_new_strict : ∀ x, StrictAbove B₂ F_new x → x ≠ v →
            ∃ g, IsGadgetVert d g ∧ gadgetRank d g < (i' + 1) * (2 * d) + 1 ∧
              (∀ a b c, g ≠ .w a b c) ∧ φ_new x = alloc g := by
          intro x hx hxv
          obtain ⟨hx_ab, hx_ne⟩ := (hStrict_new x).mp hx
          have hx_na0 : x ≠ a₀ := fun h => ha_not_above a₀ hma0 (h ▸ hx_ab)
          have hx_na1 : x ≠ a₁ := fun h => ha_not_above a₁ hma1 (h ▸ hx_ab)
          have hφ_eq : φ_new x = φ₂ x := by simp [φ_new, hx_na0, hx_na1]
          rw [hφ_eq]
          by_cases hxm : x = F₀ m
          · subst hxm
            refine ⟨triExit i' m.1, triExit_valid hd hi'_ge2 hi'_le m.2, ?_, ?_, ?_⟩
            · have := m.2
              have := Nat.add_one_mul i' (2 * d)
              unfold triExit; split_ifs <;> (simp only [gadgetRank_u, gadgetRank_u']; omega)
            · unfold triExit; split_ifs <;> (intro _ _ _ h; cases h)
            · simpa using hφ₂F m
          · obtain ⟨s, hxs⟩ := hx_ab
            have hx_neF : x ≠ F₀ s := by
              by_cases hsm : s = m
              · exact hsm ▸ hxm
              · exact hx_ne s hsm
            exact hφ₂_strict x ⟨s, hxs, hx_neF⟩ hxv
        have hφ_new_F : ∀ s : Fin (i' + 1),
            φ_new (F_new s) = alloc (triEntry d (i' + 1) s.1) := by
          intro s
          by_cases h1 : s.1 < m.1
          · have hFs : F_new s = F₀ ⟨s.1, by omega⟩ := by simp [F_new, h1]
            rw [hFs]
            have hna0 : F₀ ⟨s.1, by omega⟩ ≠ a₀ := fun h =>
              ha_not_above a₀ hma0 ⟨⟨s.1, by omega⟩, by rw [← h]; exact reaches_refl (hF₂_mem _)⟩
            have hna1 : F₀ ⟨s.1, by omega⟩ ≠ a₁ := fun h =>
              ha_not_above a₁ hma1 ⟨⟨s.1, by omega⟩, by rw [← h]; exact reaches_refl (hF₂_mem _)⟩
            have hnm : (⟨s.1, by omega⟩ : Fin i') ≠ m := fun h => by
              have hv := congrArg Fin.val h; dsimp only at hv; omega
            have hlt : s.1 < i' := by omega
            have hfin_lt : (⟨s.1, hlt⟩ : Fin i') < m := h1
            simp [φ_new, hna0, hna1, hφ₂F ⟨s.1, by omega⟩, hlt, hnm, shift, hfin_lt]
          · by_cases h2 : s.1 = m.1
            · have hFs : F_new s = a₀ := by simp [F_new, h2]
              rw [hFs]; simp [φ_new, h2]
            · by_cases h3 : s.1 = m.1 + 1
              · have hFs : F_new s = a₁ := by simp [F_new, h3]
                rw [hFs]; simp [φ_new, hane.symm, h3]
              · have hFs : F_new s = F₀ ⟨s.1 - 1, by omega⟩ := by simp [F_new, h1, h2, h3]
                rw [hFs]
                have hna0 : F₀ ⟨s.1 - 1, by omega⟩ ≠ a₀ := fun h =>
                  ha_not_above a₀ hma0
                    ⟨⟨s.1 - 1, by omega⟩, by rw [← h]; exact reaches_refl (hF₂_mem _)⟩
                have hna1 : F₀ ⟨s.1 - 1, by omega⟩ ≠ a₁ := fun h =>
                  ha_not_above a₁ hma1
                    ⟨⟨s.1 - 1, by omega⟩, by rw [← h]; exact reaches_refl (hF₂_mem _)⟩
                have hnm : (⟨s.1 - 1, by omega⟩ : Fin i') ≠ m := fun h => by
                  have hv := congrArg Fin.val h; dsimp only at hv; omega
                have hlt : s.1 - 1 < i' := by omega
                have hfin_nl : ¬ (⟨s.1 - 1, hlt⟩ : Fin i') < m := by
                  simp only [Fin.lt_def]; omega
                have hadd : s.1 - 1 + 1 = s.1 := by omega
                simp [φ_new, hna0, hna1, hφ₂F ⟨s.1 - 1, by omega⟩, hlt, hnm, shift, hfin_nl, hadd]
        refine ⟨B₂, F_new, φ_new, hsub_all, hF_new_inj, hF_new_mem, fun s => by
            dsimp only [F_new]; split_ifs
            · exact hF₀_nev _
            · exact ha0_nev
            · exact ha1_nev
            · exact hF₀_nev _,
          hF_new_anti, ?_, ?_, ?_, hφ_new_F, hφ_new_strict, ?_, ?_⟩
        · intro ℓ hℓ
          obtain ⟨s, hsℓ⟩ := hF₂_cov ℓ hℓ
          by_cases hsm : s = m
          · subst s
            have hne : F₀ m ≠ ℓ := fun h => hm_nl (h ▸ hℓ)
            obtain ⟨q, hmq, hqℓ⟩ :=
              (strictReaches_iff_exists_arc_reaches hB₂_ot.isDAG).mp ⟨hsℓ, hne⟩
            have hqm : q ∈ B₂.outNeighbors (F₀ m) := mem_outNeighbors.mpr hmq
            rw [haout, Finset.mem_insert, Finset.mem_singleton] at hqm
            rcases hqm with rfl | rfl
            · exact ⟨⟨m.1, by omega⟩, by simpa [F_new] using hqℓ⟩
            · refine ⟨⟨m.1 + 1, by omega⟩, ?_⟩
              have h1 : ¬ m.1 + 1 < m.1 := by omega
              have h2 : ¬ m.1 + 1 = m.1 := by omega
              simpa [F_new, h1, h2] using hqℓ
          · refine ⟨⟨shift s, by dsimp [shift]; split_ifs <;> omega⟩, ?_⟩
            dsimp only [F_new, shift]
            by_cases hslt : s.1 < m.1
            · simp only [hslt, ↓reduceIte, ↓reduceDIte]; exact hsℓ
            · have h1 : ¬ s.1 + 1 < m.1 := by omega
              have h2 : ¬ s.1 + 1 = m.1 := by omega
              have h3 : ¬ s.1 + 1 = m.1 + 1 := fun h => hsm (Fin.ext (by omega))
              simp only [hslt, ↓reduceIte, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel]; exact hsℓ
        · intro x hx ⟨s, hFsx⟩
          dsimp only [F_new] at hFsx
          split_ifs at hFsx with h1 h2 h3
          · exact hF₂_below x hx ⟨⟨s.1, by omega⟩, hFsx⟩
          · exact hF₂_below x hx ⟨m, reaches_trans (reaches_of_arc hma0) hFsx⟩
          · exact hF₂_below x hx ⟨m, reaches_trans (reaches_of_arc hma1) hFsx⟩
          · exact hF₂_below x hx ⟨⟨s.1 - 1, by omega⟩, hFsx⟩
        · simp [φ_new, ha0_nev.symm, ha1_nev.symm, hφ₂v]
        · -- Injectivity of `φ_new` on `Above B₂ F_new`.
          intro x y hx hy hφ
          have hclass : ∀ z, Above B₂ F_new z →
              z = v ∨ (∃ s : Fin (i' + 1), z = F_new s) ∨ (StrictAbove B₂ F_new z ∧ z ≠ v) := by
            intro z ⟨s, hzs⟩
            by_cases hzv : z = v
            · exact Or.inl hzv
            · by_cases hzF : z = F_new s
              · exact Or.inr (Or.inl ⟨s, hzF⟩)
              · exact Or.inr (Or.inr ⟨⟨s, hzs, hzF⟩, hzv⟩)
          have hv_eq : φ_new v = v := by simp [φ_new, ha0_nev.symm, ha1_nev.symm, hφ₂v]
          rcases hclass x hx with hxv0 | ⟨sx, rfl⟩ | ⟨hxs, hxv⟩ <;>
            rcases hclass y hy with hyv0 | ⟨sy, rfl⟩ | ⟨hys, hyv⟩
          · exact hxv0.trans hyv0.symm
          · rw [hxv0, hv_eq, hφ_new_F sy] at hφ
            exact absurd hφ.symm (halloc_fresh _ (triEntry_valid hd (by omega) hi2 sy.2)).1
          · obtain ⟨gy, hgy, _, _, hφy⟩ := hφ_new_strict y hys hyv
            rw [hxv0, hv_eq, hφy] at hφ
            exact absurd hφ.symm (halloc_fresh _ hgy).1
          · rw [hyv0, hv_eq, hφ_new_F sx] at hφ
            exact absurd hφ (halloc_fresh _ (triEntry_valid hd (by omega) hi2 sx.2)).1
          · rw [hφ_new_F sx, hφ_new_F sy] at hφ
            have hgEq := halloc_inj _ _ (triEntry_valid hd (by omega) hi2 sx.2)
              (triEntry_valid hd (by omega) hi2 sy.2) hφ
            exact congrArg F_new (Fin.ext (triEntry_inj hd (by omega) hi2 sx.2 sy.2 hgEq))
          · rw [hφ_new_F sx] at hφ
            obtain ⟨gy, hgy, hlt, _, hφy⟩ := hφ_new_strict y hys hyv
            rw [hφy] at hφ
            have hgEq := halloc_inj _ _ (triEntry_valid hd (by omega) hi2 sx.2) hgy hφ
            have hge := gadgetRank_lt_triEntry hd (by omega) hi2 sx.2
            rw [hgEq] at hge; omega
          · obtain ⟨gx, hgx, _, _, hφx⟩ := hφ_new_strict x hxs hxv
            rw [hyv0, hv_eq, hφx] at hφ
            exact absurd hφ (halloc_fresh _ hgx).1
          · rw [hφ_new_F sy] at hφ
            obtain ⟨gx, hgx, hlt, _, hφx⟩ := hφ_new_strict x hxs hxv
            rw [hφx] at hφ
            have hgEq := halloc_inj _ _ hgx (triEntry_valid hd (by omega) hi2 sy.2) hφ
            have hge := gadgetRank_lt_triEntry hd (by omega) hi2 sy.2
            rw [← hgEq] at hge; omega
          · obtain ⟨hx0, _⟩ := (hStrict_new x).mp hxs
            obtain ⟨hy0, _⟩ := (hStrict_new y).mp hys
            have hx_na0 : x ≠ a₀ := fun h => ha_not_above a₀ hma0 (h ▸ hx0)
            have hx_na1 : x ≠ a₁ := fun h => ha_not_above a₁ hma1 (h ▸ hx0)
            have hy_na0 : y ≠ a₀ := fun h => ha_not_above a₀ hma0 (h ▸ hy0)
            have hy_na1 : y ≠ a₁ := fun h => ha_not_above a₁ hma1 (h ▸ hy0)
            have h1 : φ_new x = φ₂ x := by simp [φ_new, hx_na0, hx_na1]
            have h2 : φ_new y = φ₂ y := by simp [φ_new, hy_na0, hy_na1]
            rw [h1, h2] at hφ
            exact hφ₂_inj x y hx0 hy0 hφ
        · -- Arc preservation of `φ_new` on `Above B₂ F_new`.
          intro e he he2
          rcases (hAbove_new e.2).mp he2 with h0 | h1 | he2₀
          · have he1 : e.1 = F₀ m := by
              have ha0_nr : a₀ ≠ B₂.root hB₂_ot.isRooted := fun hr =>
                (inDeg_eq_zero_iff.mp (B₂.inDeg_root hB₂_ot.isRooted)) (F₀ m) (hr ▸ hma0)
              exact (hB₂_ot.eq_parent (B₂.snd_mem_verts hma0) ha0_nr (h0 ▸ he)).trans
                (hB₂_ot.eq_parent (B₂.snd_mem_verts hma0) ha0_nr hma0).symm
            have hm_na0 : F₀ m ≠ a₀ := fun h =>
              ha_not_above a₀ hma0 ⟨m, h ▸ reaches_refl (hF₂_mem m)⟩
            have hm_na1 : F₀ m ≠ a₁ := fun h =>
              ha_not_above a₁ hma1 ⟨m, h ▸ reaches_refl (hF₂_mem m)⟩
            rw [he1, h0]
            have hφ1 : φ_new (F₀ m) = alloc (triExit i' m.1) := by
              simp [φ_new, hm_na0, hm_na1, hφ₂F m]
            have hφ2 : φ_new a₀ = alloc (triEntry d (i' + 1) m.1) := by simp [φ_new]
            rw [hφ1, hφ2, mem_stretchGadgetArcs_iff]
            exact ⟨.inr (triExit i' m.1), .inl (triEntry d (i' + 1) m.1),
              triExit_valid hd hi'_ge2 hi'_le m.2, triExit_to_left hd hi'_ge2 hi'_le m.2, rfl⟩
          · have he1 : e.1 = F₀ m := by
              have ha1_nr : a₁ ≠ B₂.root hB₂_ot.isRooted := fun hr =>
                (inDeg_eq_zero_iff.mp (B₂.inDeg_root hB₂_ot.isRooted)) (F₀ m) (hr ▸ hma1)
              exact (hB₂_ot.eq_parent (B₂.snd_mem_verts hma1) ha1_nr (h1 ▸ he)).trans
                (hB₂_ot.eq_parent (B₂.snd_mem_verts hma1) ha1_nr hma1).symm
            have hm_na0 : F₀ m ≠ a₀ := fun h =>
              ha_not_above a₀ hma0 ⟨m, h ▸ reaches_refl (hF₂_mem m)⟩
            have hm_na1 : F₀ m ≠ a₁ := fun h =>
              ha_not_above a₁ hma1 ⟨m, h ▸ reaches_refl (hF₂_mem m)⟩
            rw [he1, h1]
            have hφ1 : φ_new (F₀ m) = alloc (triExit i' m.1) := by
              simp [φ_new, hm_na0, hm_na1, hφ₂F m]
            have hφ2 : φ_new a₁ = alloc (triEntry d (i' + 1) (m.1 + 1)) := by
              simp [φ_new, hane.symm]
            rw [hφ1, hφ2, mem_stretchGadgetArcs_iff]
            exact ⟨.inr (triExit i' m.1), .inl (triEntry d (i' + 1) (m.1 + 1)),
              triExit_valid hd hi'_ge2 hi'_le m.2, triExit_to_right hd hi'_ge2 hi'_le m.2, rfl⟩
          · have he1₀ : Above B₂ F₀ e.1 :=
              ⟨he2₀.choose, reaches_trans (reaches_of_arc he) he2₀.choose_spec⟩
            have he1_na0 : e.1 ≠ a₀ := fun h => ha_not_above a₀ hma0 (h ▸ he1₀)
            have he1_na1 : e.1 ≠ a₁ := fun h => ha_not_above a₁ hma1 (h ▸ he1₀)
            have he2_na0 : e.2 ≠ a₀ := fun h => ha_not_above a₀ hma0 (h ▸ he2₀)
            have he2_na1 : e.2 ≠ a₁ := fun h => ha_not_above a₁ hma1 (h ▸ he2₀)
            have h1 : φ_new e.1 = φ₂ e.1 := by simp [φ_new, he1_na0, he1_na1]
            have h2 : φ_new e.2 = φ₂ e.2 := by simp [φ_new, he2_na0, he2_na1]
            rw [h1, h2]
            exact hφ₂_arcs e he he2₀
  -- Specialize `hlevel` at `i = d`: every `F s` is a leaf of `B`, and `Above B_d F = B_d.verts`!
  obtain ⟨B_d, F, φ_d, hsub_d, hF_inj, hF_mem, hF_nev, hF_anti, hF_cov, hF_below,
    hφdv, hφdF, hφd_strict, hφd_inj, hφd_arcs⟩ := hlevel d (by omega) le_rfl
  obtain ⟨hBd_ot, hBd_L, _⟩ := hsub_d.isOutTree hB
  have hF_leaves : ∀ s : Fin d, F s ∈ B.leaves := by
    -- Each `F s` reaches at least 1 leaf of `B`, and distinct `F s` reach disjoint leaves!
    have hdisj_L : ∀ s₁ s₂ : Fin d, s₁ ≠ s₂ →
        ∀ ℓ, B_d.Reaches (F s₁) ℓ → B_d.Reaches (F s₂) ℓ → False := by
      intro s₁ s₂ hne ℓ h1 h2
      rcases hBd_ot.ancestors_linear h1 h2 with h12 | h21
      · exact hF_anti s₁ s₂ hne h12
      · exact hF_anti s₂ s₁ hne.symm h21
    have hnonempty : ∀ s : Fin d, ∃ ℓ ∈ B.leaves, B_d.Reaches (F s) ℓ := by
      intro s
      obtain ⟨ℓ, hℓ⟩ := hBd_ot.isDAG.subtree_leaves_nonempty (hF_mem s)
      obtain ⟨hℓL, hFℓ⟩ := mem_subtree_leaves.mp hℓ
      exact ⟨ℓ, hBd_L ▸ hℓL, hFℓ⟩
    let pick : Fin d → V := fun s => (hnonempty s).choose
    have hpick_mem : ∀ s, pick s ∈ B.leaves := fun s => (hnonempty s).choose_spec.1
    have hpick_r : ∀ s, B_d.Reaches (F s) (pick s) := fun s => (hnonempty s).choose_spec.2
    have hpick_inj : Function.Injective pick := fun s₁ s₂ hEq => by
      by_contra hne
      exact hdisj_L s₁ s₂ hne (pick s₁) (hpick_r s₁) (hEq ▸ hpick_r s₂)
    have hpick_surj : Finset.univ.image pick = B.leaves := by
      refine Finset.eq_of_subset_of_card_le (fun ℓ hℓ => by
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hℓ; exact hpick_mem s) ?_
      rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_fin, hB_card_leaves]
    intro s
    -- If `F s` weren't a leaf of `B`, it would have 2 children, each reaching a distinct leaf!
    by_contra hnl
    have hFs_B : F s ∈ B.verts := hF_below (F s) (hF_mem s) ⟨s, reaches_refl (hF_mem s)⟩
    have hdeg_pres : ∀ {P Q : FinDigraph V}, IsSubdivisionOf Q P →
        ∀ y ∈ P.verts, Q.outDeg y = P.outDeg y := by
      intro P Q h
      induction h with
      | refl => intro _ _; rfl
      | @tail C _ h1 hstep ih' =>
        intro y hy
        obtain ⟨u, w, z, huw, hz, hvc, hac⟩ := hstep
        have hyC : y ∈ C.verts := by
          clear ih' u w z huw hz hvc hac
          induction h1 with
          | refl => exact hy
          | tail _ hs' ih'' =>
            obtain ⟨_, _, _, _, _, hqv, _⟩ := hs'
            exact hqv ▸ Finset.mem_insert_of_mem ih''
        exact (IsSubdivStep.degrees huw hz hvc hac).2.2.1 y hyC |>.2.trans (ih' y hy)
    have hout2 : B_d.outDeg (F s) = 2 :=
      (hdeg_pres hsub_d (F s) hFs_B).trans (hB_bin (F s) hFs_B hnl)
    obtain ⟨c₀, c₁, hcne, hcout⟩ := Finset.card_eq_two.mp hout2
    have hc0 : (F s, c₀) ∈ B_d.arcs := mem_outNeighbors.mp (hcout ▸ Finset.mem_insert_self _ _)
    have hc1 : (F s, c₁) ∈ B_d.arcs :=
      mem_outNeighbors.mp (hcout ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨ℓ₀, hℓ₀⟩ := hBd_ot.isDAG.subtree_leaves_nonempty (B_d.snd_mem_verts hc0)
    obtain ⟨ℓ₁, hℓ₁⟩ := hBd_ot.isDAG.subtree_leaves_nonempty (B_d.snd_mem_verts hc1)
    obtain ⟨hℓ₀L, hc₀ℓ₀⟩ := mem_subtree_leaves.mp hℓ₀
    obtain ⟨hℓ₁L, hc₁ℓ₁⟩ := mem_subtree_leaves.mp hℓ₁
    have hℓne : ℓ₀ ≠ ℓ₁ := fun h =>
      hBd_ot.disjoint_reaches_of_ne_children hc0 hc1 hcne hc₀ℓ₀ (h ▸ hc₁ℓ₁)
    have hℓ₀_img : ℓ₀ ∈ Finset.univ.image pick := hpick_surj ▸ hBd_L ▸ hℓ₀L
    have hℓ₁_img : ℓ₁ ∈ Finset.univ.image pick := hpick_surj ▸ hBd_L ▸ hℓ₁L
    obtain ⟨s₀, _, hs₀⟩ := Finset.mem_image.mp hℓ₀_img
    obtain ⟨s₁, _, hs₁⟩ := Finset.mem_image.mp hℓ₁_img
    have hs₀_eq : s₀ = s := by
      by_contra hne
      exact hdisj_L s₀ s hne ℓ₀ (hs₀ ▸ hpick_r s₀) (reaches_trans (reaches_of_arc hc0) hc₀ℓ₀)
    have hs₁_eq : s₁ = s := by
      by_contra hne
      exact hdisj_L s₁ s hne ℓ₁ (hs₁ ▸ hpick_r s₁) (reaches_trans (reaches_of_arc hc1) hc₁ℓ₁)
    subst hs₀_eq; subst hs₁_eq
    exact hℓne (hs₀.symm.trans hs₁)
  -- Pass C: advance interior slots `0 < s < d - 1` from `u d (s+1)` to `w 1 s 2 = rowIn 1 s`!
  have hpassC : ∀ (k : ℕ) (hk : k ≤ d),
      let tgt : Fin d → GadgetVert := fun s =>
        if s.1 < k then rowIn 1 s.1 else triEntry d d s.1
      ∃ (B_c : FinDigraph V) (φ_c : V → V),
        IsSubdivisionOf B_c B_d ∧
        (∀ s, F s ∈ B_c.verts) ∧
        (∀ s₁ s₂, s₁ ≠ s₂ → ¬ B_c.Reaches (F s₁) (F s₂)) ∧
        (∀ ℓ ∈ B.leaves, ∃ s, B_c.Reaches (F s) ℓ) ∧
        (∀ x ∈ B_c.verts, (∃ s, B_c.Reaches (F s) x) → x ∈ B.verts) ∧
        φ_c v = v ∧
        (∀ s, φ_c (F s) = alloc (tgt s)) ∧
        (∀ x, StrictAbove B_c F x → x ≠ v →
          ∃ g, IsGadgetVert d g ∧ (∀ a b c, g ≠ .w a b c) ∧ φ_c x = alloc g) ∧
        (∀ x y, Above B_c F x → Above B_c F y → φ_c x = φ_c y → x = y) ∧
        (∀ e ∈ B_c.arcs, Above B_c F e.2 →
          (φ_c e.1, φ_c e.2) ∈ stretchGadgetArcs v hd child alloc) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨B_d, φ_d, .refl, hF_mem, hF_anti, hF_cov, hF_below, hφdv,
        fun s => by simpa using hφdF s, fun x hx hxv => ?_, hφd_inj, hφd_arcs⟩
      obtain ⟨g, hg, _, hnw, hφ⟩ := hφd_strict x hx hxv
      exact ⟨g, hg, hnw, hφ⟩
    | succ k' ihC =>
      obtain ⟨B_c, φ_c, hsub_c, hFc_mem, hFc_anti, hFc_cov, hFc_below, hφcv, hφcF,
        hφc_strict, hφc_inj, hφc_arcs⟩ := ihC (Nat.le_of_succ_le hk)
      let s₀ : Fin d := ⟨k', by omega⟩
      let tgt1 : Fin d → GadgetVert := fun s => if s.1 < k' then rowIn 1 s.1 else triEntry d d s.1
      let tgt2 : Fin d → GadgetVert := fun s =>
        if s.1 < k' + 1 then rowIn 1 s.1 else triEntry d d s.1
      by_cases hmid : 0 < k' ∧ k' < d - 1
      · have hval1 : ∀ s, IsGadgetVert d (tgt1 s) := fun s => by
          dsimp only [tgt1]; split_ifs
          · exact rowIn_valid hd le_rfl (by omega) s.2
          · exact triEntry_valid hd (by omega) le_rfl s.2
        have hg_new_val : IsGadgetVert d (rowIn 1 k') := rowIn_valid hd le_rfl (by omega) (by omega)
        have htgt1_s0 : tgt1 s₀ = .u d (k' + 1) := by
          simp [tgt1, s₀, triEntry, show ¬ k' = 0 by omega, show ¬ k' = d - 1 by omega]
        have hg_arc : Sum.inl (rowIn 1 k') ∈ stretchSucc d hd (.inr (tgt1 s₀)) := by
          rw [htgt1_s0]; rw [rowIn_eq_ite]
          simp only [show ¬ k' = 0 by omega, ↓reduceIte, stretchSucc_u]
          have h1 : ¬ d < d - 1 := by omega
          have h2 : ¬ d = d - 1 := by omega
          simp [h1, h2]
        have hnew_fresh : ∀ x, Above B_c F x → x ≠ F s₀ → φ_c x ≠ alloc (rowIn 1 k') := by
          intro x ⟨s, hxs⟩ hne hEq
          by_cases hxv : x = v
          · subst hxv; rw [hφcv] at hEq; exact (halloc_fresh _ hg_new_val).1 hEq.symm
          · by_cases hxF : x = F s
            · subst hxF
              have hss : s ≠ s₀ := fun h => hne (h ▸ rfl)
              rw [hφcF s] at hEq
              have hgEq := halloc_inj _ _ (hval1 s) hg_new_val hEq
              simp only [tgt1, rowIn_eq_ite, triEntry] at hgEq
              have h0 : ¬ k' = 0 := by omega
              simp only [lt_irrefl, h0, ↓reduceIte] at hgEq
              split_ifs at hgEq <;>
                simp only [GadgetVert.w.injEq] at hgEq <;>
                exact hss (Fin.ext (by omega))
            · obtain ⟨g, hg, hnw, hφx⟩ := hφc_strict x ⟨s, hxs, hxF⟩ hxv
              rw [hφx] at hEq
              have hgEq := halloc_inj _ _ hg hg_new_val hEq
              rw [rowIn_eq_ite] at hgEq
              simp only [show ¬ k' = 0 by omega, ↓reduceIte] at hgEq
              exact hnw 1 k' 2 hgEq
        have hstepC := advance_one_frontier_slot hd halloc_fresh halloc_inj hB hBr
          (hsub_c.trans hsub_d) hFc_mem hF_nev hFc_anti hFc_below hval1 hφcv hφcF hφc_strict
          hφc_inj hφc_arcs s₀ (rowIn 1 k') hg_new_val hg_arc
          (by rw [htgt1_s0]; intro _ _ _ h; cases h) hnew_fresh
        obtain ⟨B_c', φ_c', hsub_c', hFc'_mem, hFc'_anti, hFc'_cov', hFc'_below, hφc'v, hφc'F,
          hφc'_strict, hφc'_inj, hφc'_arcs⟩ := hstepC
        refine ⟨B_c', φ_c', hsub_c'.trans hsub_c, hFc'_mem, hFc'_anti,
          fun ℓ hℓ => hFc'_cov' ℓ hℓ (hFc_cov ℓ hℓ), hFc'_below, hφc'v, ?_, ?_, hφc'_inj, hφc'_arcs⟩
        · intro s
          rw [hφc'F s]; congr 1
          dsimp only [tgt1, tgt2, s₀]
          by_cases h1 : s = ⟨k', by omega⟩
          · subst h1; simp
          · have hne : s.1 ≠ k' := fun h => h1 (Fin.ext h)
            have hiff : s.1 < k' + 1 ↔ s.1 < k' := by omega
            simp [h1, hiff]
        · intro x hx hxv
          obtain ⟨g, hg, hnw, hφx, _⟩ := hφc'_strict x hx hxv
          exact ⟨g, hg, hnw, hφx⟩
      · have hEq_tgt : tgt2 = tgt1 := by
          funext s; dsimp only [tgt1, tgt2]
          by_cases hsk : s.1 = k'
          · have h1 : s.1 < k' + 1 := by omega
            have h2 : ¬ s.1 < k' := by omega
            simp only [h1, h2, ↓reduceIte]
            rw [hsk]
            rcases (show k' = 0 ∨ k' = d - 1 by omega) with rfl | rfl
            · simp [rowIn_eq_ite, triEntry]
            · have : ¬ d - 1 = 0 := by omega
              simp [rowIn_eq_ite, triEntry, this]
          · have hiff : s.1 < k' + 1 ↔ s.1 < k' := by omega
            simp [hiff]
        exact ⟨B_c, φ_c, hsub_c, hFc_mem, hFc_anti, hFc_cov, hFc_below, hφcv,
          fun s => by change φ_c (F s) = alloc (tgt2 s); rw [hEq_tgt]; exact hφcF s,
          hφc_strict, hφc_inj, hφc_arcs⟩
  obtain ⟨B_u, φ_u, hsub_c, hFu_mem, _, _, _, hφuv, hφuF, hφu_strict, hφu_inj, hφu_arcs⟩ :=
    hpassC d le_rfl
  have hsub_u : IsSubdivisionOf B_u B := hsub_c.trans hsub_d
  obtain ⟨hBu_ot, hBu_L, _⟩ := hsub_u.isOutTree hB
  have hF_surj : ∀ ℓ ∈ B.leaves, ∃ s : Fin d, F s = ℓ := by
    have himg : Finset.univ.image F = B.leaves := by
      refine Finset.eq_of_subset_of_card_le (fun ℓ hℓ => by
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hℓ; exact hF_leaves s) ?_
      rw [Finset.card_image_of_injective _ hF_inj, Finset.card_fin, hB_card_leaves]
    intro ℓ hℓ
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (himg.symm ▸ hℓ)
    exact ⟨s, hs⟩
  have hall_above : ∀ x ∈ B_u.verts, Above B_u F x := by
    intro x hx
    obtain ⟨ℓ, hℓ⟩ := hBu_ot.isDAG.subtree_leaves_nonempty hx
    obtain ⟨hℓL, hxℓ⟩ := mem_subtree_leaves.mp hℓ
    obtain ⟨s, rfl⟩ := hF_surj ℓ (hBu_L ▸ hℓL)
    exact ⟨s, hxℓ⟩
  refine ⟨B_u, F, φ_u, hsub_u, hF_inj, hF_leaves, hφuv,
    fun s => by simpa [s.2] using hφuF s, ?_,
    fun x hx y hy hφ => hφu_inj x y (hall_above x hx) (hall_above y hy) hφ,
    fun e he => hφu_arcs e he (hall_above e.2 (B_u.snd_mem_verts he))⟩
  intro x hx hxv hxnl
  obtain ⟨s, hxs⟩ := hall_above x hx
  have hne : x ≠ F s := fun h => hxnl (h ▸ hF_leaves s)
  exact hφu_strict x ⟨s, hxs, hne⟩ hxv


end UpperTriangle

end Papers.arxiv_2511_20771
