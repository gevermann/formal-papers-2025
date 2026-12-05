module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Maezawa, Akira Saito, "Preorder
   induced by rainbow forbidden subgraphs", arXiv:2502.00667, https://arxiv.org/abs/2502.00667,
   DOI: https://doi.org/10.1016/j.disc.2025.114817. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_00667/README.md.
-/

public import Papers.arxiv_2502_00667.BarbellAndCycles
public import Papers.arxiv_2502_00667.NextMinimumPathFive
public import Papers.arxiv_2502_00667.TreeIncomparability

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Tactic.FinCases

/-!
# Stars Interval Characterization, Covers in `HClass`, and Section 4 Remarks

Formalizes the immediate-successor classes above $\{K_{1,3}, K_{1,3}^+\}$, the star-interval
theorem, and the final corollary of Section 5 (`arXiv:2502.00667`, lines 2121–2125 and
2415–2499), together with the Section 4 remarks (lines 1066–1090, 1255–1268) and a joint witness
theorem on `HClass`:
- **Immediate successors of the minimum element** (L2121–2125): $\{P_5\}$
  (`rainbowEquiv_pathGraph_five_iff`, `toHClass_eq_pathGraph_five_iff`), $\{C_3\}$
  (`rainbowEquiv_cycleGraph_three_iff`, `toHClass_eq_cycleGraph_three_iff`), and
  $\{K_{1,4}, K_{1,4}^+\}$ are precisely the pairwise distinct covers of $\{K_{1,3}, K_{1,3}^+\}$
  in $(\mathcal{H}/\!\equiv, \le)$ (`covBy_toHClass_starGraph_three_iff`,
  `hclass_covBy_min_pairwise_ne`);
- **Theorem `\ref{stars}`**: for integers $3 \le k_1 \le k_2$ and $H \in \mathcal{H}$, if
  $K_{1,k_1} \le H$ and $H \le K_{1,k_2}$, then $H \simeq K_{1,k}$ or $H \simeq K_{1,k}^+$ for
  some $k_1 \le k \le k_2$ (`iso_starGraph_or_subdividedStar_between_of_rainbowPreorder`);
- **Final `Corollary`**: for each $k \ge 3$, the $\equiv$-equivalence class of $K_{1,k}$ in
  $\mathcal{H}$ is $\{K_{1,k}, K_{1,k}^+\}$ (`rainbowEquiv_starGraph_iff`,
  `toHClass_eq_starGraph_iff`) and $\{K_{1,k+1}, K_{1,k+1}^+\}$ covers $\{K_{1,k}, K_{1,k}^+\}$
  in $(\mathcal{H}/\!\equiv, \le)$ (`covBy_toHClass_starGraph_succ`);
- **Section 4 remarks**: $C_l \not\le T$ for trees $T$ (`not_rainbowPreorder_cycleGraph_of_isTree`),
  branch-vertex bounds when $T \le C_l$ (`rainbowPreorder_cycleGraph_branch_bounds`),
  $P_k \not\le C_l$ for $3 \le l \le k - 3$
  (`not_rainbowPreorder_pathGraph_cycleGraph_of_le_sub_three`),
  $S_{2,2,1} \not\le C_3$ (`not_rainbowPreorder_spider221_cycleGraph_three`),
  $S_{3,1,1} \not\le C_3$ (`not_rainbowPreorder_spider311_cycleGraph_three`), and sharpness of
  Theorem `\ref{invariants}` (1)–(3) at $(S_{2,2,1}, C_4)$
  (`invariants_sharpness_spider221_cycleGraph_four`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00667.rainbowEquiv_pathGraph_five_iff`,
  `Papers.arxiv_2502_00667.toHClass_eq_pathGraph_five_iff`
- `Papers.arxiv_2502_00667.rainbowEquiv_cycleGraph_three_iff`,
  `Papers.arxiv_2502_00667.toHClass_eq_cycleGraph_three_iff`
- `Papers.arxiv_2502_00667.covBy_toHClass_starGraph_three_iff`,
  `Papers.arxiv_2502_00667.hclass_covBy_min_pairwise_ne`
- `Papers.arxiv_2502_00667.iso_starGraph_or_subdividedStar_between_of_rainbowPreorder`
- `Papers.arxiv_2502_00667.rainbowEquiv_starGraph_iff`,
  `Papers.arxiv_2502_00667.toHClass_eq_starGraph_iff`,
  `Papers.arxiv_2502_00667.covBy_toHClass_starGraph_succ`
- `Papers.arxiv_2502_00667.not_rainbowPreorder_pathGraph_cycleGraph_of_le_sub_three`
- `Papers.arxiv_2502_00667.not_rainbowPreorder_spider221_cycleGraph_three`
- `Papers.arxiv_2502_00667.not_rainbowPreorder_spider311_cycleGraph_three`
- `Papers.arxiv_2502_00667.invariants_sharpness_spider221_cycleGraph_four`

## Source correspondence

Corresponds to `rainbow_forbidden_for_arXiv.tex`, Section 5
(lines 2121–2125 and 2415–2499: immediate successors of $\{K_{1,3}, K_{1,3}^+\}$,
Theorem `\label{stars}`, and final `Corollary`) and Section 4 remarks (lines 1066–1090,
1255–1268).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_00667

open SimpleGraph

/-! ### 1. Stars Interval Theorem and Equivalence Class Corollary (`Theorem \ref{stars}`) -/

private lemma starGraph_isContained_starGraph {k m : ℕ} (hkm : k ≤ m) :
    starGraph (0 : Fin (k + 1)) ⊑ starGraph (0 : Fin (m + 1)) := by
  refine ⟨⟨⟨Fin.castLE (Nat.add_le_add_right hkm 1), fun {u v} huv ↦ ?_⟩,
    Fin.castLE_injective (Nat.add_le_add_right hkm 1)⟩⟩
  rw [starGraph_adj] at huv ⊢
  refine ⟨(Fin.castLE_injective (Nat.add_le_add_right hkm 1)).ne huv.1, ?_⟩
  rcases huv.2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma not_isRainbowFree_starGraph_starDefault {n k : ℕ} (hkn : k + 1 ≤ n) :
    ¬ (EdgeLabeling.ofSym2 ⊤ (starDefaultSym2 n n)).IsRainbowFree
      (starGraph (0 : Fin (k + 1))) := by
  let C : TopEdgeLabeling (Fin n) ℕ := EdgeLabeling.ofSym2 ⊤ (starDefaultSym2 n n)
  let g : Copy (starGraph (0 : Fin (k + 1))) (⊤ : SimpleGraph (Fin n)) :=
    ⟨⟨Fin.castLE hkn, fun h ↦
        (Fin.castLE_injective hkn).ne ((starGraph (0 : Fin (k + 1))).ne_of_adj h)⟩,
      Fin.castLE_injective hkn⟩
  intro hfree
  refine hfree g ?_
  rw [EdgeLabeling.isRainbowGraphCopy_iff_get]
  have hcol : ∀ {u v : Fin (k + 1)} (huv : (starGraph (0 : Fin (k + 1))).Adj u v),
      C.get (g u) (g v) (g.toHom.map_adj huv) = if u.val = 0 then v.val else u.val := by
    intro u v huv
    rcases starGraph_adj.mp huv with ⟨hne, hu0 | hv0⟩
    · have hu_eq : u.val = 0 := congrArg Fin.val hu0
      have hv_pos : 0 < v.val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext (hu_eq.trans h.symm))
      simp only [hu_eq, ↓reduceIte]
      exact starDefaultSym2_get_zero (z := g u) (v := g v) hu_eq hv_pos (g.toHom.map_adj huv)
    · have hv_eq : v.val = 0 := congrArg Fin.val hv0
      have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext (h.trans hv_eq.symm))
      have hu0 : u.val ≠ 0 := by omega
      simp only [hu0, ↓reduceIte]
      exact (C.get_comm (g v) (g u) (g.toHom.map_adj huv)).trans
        (starDefaultSym2_get_zero (z := g v) (v := g u) hv_eq hu_pos (g.toHom.map_adj huv).symm)
  intro u₁ v₁ u₂ v₂ h₁ h₂ heq
  rw [hcol h₁, hcol h₂] at heq
  rcases starGraph_adj.mp h₁ with ⟨_, hu₁ | hv₁⟩ <;>
    rcases starGraph_adj.mp h₂ with ⟨_, hu₂ | hv₂⟩
  · have h1 : u₁.val = 0 := congrArg Fin.val hu₁
    have h2 : u₂.val = 0 := congrArg Fin.val hu₂
    simp only [h1, ↓reduceIte, h2] at heq
    exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (h1.trans h2.symm), Fin.ext heq⟩)
  · have h1 : u₁.val = 0 := congrArg Fin.val hu₁
    have h2 : v₂.val = 0 := congrArg Fin.val hv₂
    have hu2 : u₂ ≠ 0 := fun h ↦ ((starGraph (0 : Fin (k + 1))).ne_of_adj h₂) (h.trans hv₂.symm)
    have hu2' : u₂.val ≠ 0 := fun h ↦ hu2 (Fin.ext h)
    simp only [h1, ↓reduceIte, hu2'] at heq
    exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (h1.trans h2.symm), Fin.ext heq⟩)
  · have h1 : v₁.val = 0 := congrArg Fin.val hv₁
    have h2 : u₂.val = 0 := congrArg Fin.val hu₂
    have hu1 : u₁ ≠ 0 := fun h ↦ ((starGraph (0 : Fin (k + 1))).ne_of_adj h₁) (h.trans hv₁.symm)
    have hu1' : u₁.val ≠ 0 := fun h ↦ hu1 (Fin.ext h)
    simp only [hu1', ↓reduceIte, h2] at heq
    exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext heq, Fin.ext (h1.trans h2.symm)⟩)
  · have h1 : v₁.val = 0 := congrArg Fin.val hv₁
    have h2 : v₂.val = 0 := congrArg Fin.val hv₂
    have hu1 : u₁ ≠ 0 := fun h ↦ ((starGraph (0 : Fin (k + 1))).ne_of_adj h₁) (h.trans hv₁.symm)
    have hu2 : u₂ ≠ 0 := fun h ↦ ((starGraph (0 : Fin (k + 1))).ne_of_adj h₂) (h.trans hv₂.symm)
    have hu1' : u₁.val ≠ 0 := fun h ↦ hu1 (Fin.ext h)
    have hu2' : u₂.val ≠ 0 := fun h ↦ hu2 (Fin.ext h)
    simp only [hu1', ↓reduceIte, hu2'] at heq
    exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext heq, Fin.ext (h1.trans h2.symm)⟩)

/-- For integers $3 \le k_1 \le k_2$ and $H \in \mathcal{H}$, if $K_{1,k_1} \le H$ and
$H \le K_{1,k_2}$ in the rainbow-forbidden preorder, then $H \simeq K_{1,k}$ or
$H \simeq K_{1,k}^+$ for some $k_1 \le k \le k_2$. -/
theorem iso_starGraph_or_subdividedStar_between_of_rainbowPreorder
    {W : Type*} [Finite W] {H : SimpleGraph W} (hH : IsInFamilyH H)
    {k₁ k₂ : ℕ} (hk₁ : 3 ≤ k₁) (hk₁₂ : k₁ ≤ k₂)
    (hle₁ : RainbowPreorder (starGraph (0 : Fin (k₁ + 1))) H)
    (hle₂ : RainbowPreorder H (starGraph (0 : Fin (k₂ + 1)))) :
    ∃ k : ℕ, k₁ ≤ k ∧ k ≤ k₂ ∧
      (Nonempty (H ≃g starGraph (0 : Fin (k + 1))) ∨ Nonempty (H ≃g subdividedStar k)) := by
  have hT : H.IsTree := isTree_of_rainbowPreorder_isTree hH
    (isInFamilyH_starGraph (by omega)) (isTree_starGraph 0) hle₂
  obtain ⟨t₀, _, hforall⟩ := hle₂.exists_threshold_forall_finite
  let t := max t₀ (k₂ + 1)
  have ht0 : t₀ ≤ t := le_max_left _ _
  have htk : k₂ + 1 ≤ t := le_max_right _ _
  have ht3 : 3 ≤ t := by omega
  let C : TopEdgeLabeling (Fin t) ℕ := EdgeLabeling.ofSym2 ⊤ (starDefaultSym2 t t)
  have hnotH : ¬ C.IsRainbowFree H := fun hfreeH ↦
    not_isRainbowFree_starGraph_starDefault htk
      (hforall C (ht0.trans (starDefaultColoring_colorCount ht3)) hfreeH)
  obtain ⟨f, hf⟩ := EdgeLabeling.not_isRainbowFree_iff.mp hnotH
  obtain ⟨k, hk3, hiso⟩ := exists_iso_starGraph_or_subdividedStar_of_starDefault hH hT f hf
  have heqv : RainbowEquiv H (starGraph (0 : Fin (k + 1))) := by
    rcases hiso with h | h
    · obtain ⟨e⟩ := h
      exact RainbowEquiv.of_iso e
    · obtain ⟨e⟩ := h
      exact (RainbowEquiv.of_iso e).trans (rainbowEquiv_subdividedStar_starGraph (by omega))
  have hk_le : k ≤ k₂ := by
    by_contra hgt
    have hsucc : k₂ + 1 ≤ k := by omega
    have hpre : RainbowPreorder (starGraph (0 : Fin (k₂ + 2))) (starGraph (0 : Fin (k₂ + 1))) :=
      ((RainbowPreorder.of_isContained (starGraph_isContained_starGraph hsucc)).trans
        heqv.2).trans hle₂
    exact not_rainbowPreorder_starGraph_succ (by omega : 2 ≤ k₂) hpre
  have hk_ge : k₁ ≤ k := by
    by_contra hlt
    have hsucc : k + 1 ≤ k₁ := by omega
    have hpre : RainbowPreorder (starGraph (0 : Fin (k + 2))) (starGraph (0 : Fin (k + 1))) :=
      ((RainbowPreorder.of_isContained (starGraph_isContained_starGraph hsucc)).trans
        hle₁).trans heqv.1
    exact not_rainbowPreorder_starGraph_succ (by omega : 2 ≤ k) hpre
  exact ⟨k, hk_ge, hk_le, hiso⟩

/-- For every integer $k \ge 3$ and $H \in \mathcal{H}$, $H \equiv K_{1,k}$ holds if and only if
$H \simeq K_{1,k}$ or $H \simeq K_{1,k}^+$. -/
theorem rainbowEquiv_starGraph_iff {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : IsInFamilyH H) {k : ℕ} (hk : 3 ≤ k) :
    RainbowEquiv H (starGraph (0 : Fin (k + 1))) ↔
      Nonempty (H ≃g starGraph (0 : Fin (k + 1))) ∨ Nonempty (H ≃g subdividedStar k) := by
  constructor
  · intro heqv
    obtain ⟨m, hm1, hm2, hiso⟩ :=
      iso_starGraph_or_subdividedStar_between_of_rainbowPreorder hH hk le_rfl heqv.2 heqv.1
    have hmk : m = k := by omega
    subst hmk
    exact hiso
  · rintro (h | h)
    · obtain ⟨e⟩ := h
      exact RainbowEquiv.of_iso e
    · obtain ⟨e⟩ := h
      exact (RainbowEquiv.of_iso e).trans (rainbowEquiv_subdividedStar_starGraph (by omega))

/-- In $(\mathcal{H}/\!\equiv, \le)$, the equivalence class of $K_{1,k}$ ($k \ge 3$) consists
precisely of graphs in $\mathcal{H}$ isomorphic to $K_{1,k}$ or $K_{1,k}^+$. -/
theorem toHClass_eq_starGraph_iff {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : IsInFamilyH H) {k : ℕ} (hk : 3 ≤ k) :
    toHClass H hH = toHClass (starGraph (0 : Fin (k + 1))) (isInFamilyH_starGraph hk) ↔
      Nonempty (H ≃g starGraph (0 : Fin (k + 1))) ∨ Nonempty (H ≃g subdividedStar k) := by
  rw [toHClass_eq_toHClass_iff]
  exact rainbowEquiv_starGraph_iff hH hk

/-- For every integer $k \ge 3$, $\{K_{1,k+1}, K_{1,k+1}^+\}$ covers $\{K_{1,k}, K_{1,k}^+\}$ in
$(\mathcal{H}/\!\equiv, \le)$. -/
theorem covBy_toHClass_starGraph_succ {k : ℕ} (hk : 3 ≤ k) :
    toHClass (starGraph (0 : Fin (k + 1))) (isInFamilyH_starGraph hk) ⋖
      toHClass (starGraph (0 : Fin (k + 2))) (isInFamilyH_starGraph (by omega)) := by
  refine ⟨?_, ?_⟩
  · refine lt_of_le_not_ge ?_ ?_
    · exact (toHClass_le_toHClass_iff (isInFamilyH_starGraph hk)
        (isInFamilyH_starGraph (by omega))).mpr
        (RainbowPreorder.of_isContained (starGraph_isContained_starGraph (by omega)))
    · intro hge
      rw [toHClass_le_toHClass_iff] at hge
      exact not_rainbowPreorder_starGraph_succ (by omega : 2 ≤ k) hge
  · intro c hkc hck
    obtain ⟨A, rfl⟩ := HClass.exists_rep c
    have hle₁ : RainbowPreorder (starGraph (0 : Fin (k + 1))) A.graph :=
      (toHClass_le_toHClass_iff (isInFamilyH_starGraph hk) A.mem_H).mp hkc.le
    have hle₂ : RainbowPreorder A.graph (starGraph (0 : Fin (k + 2))) :=
      (toHClass_le_toHClass_iff A.mem_H (isInFamilyH_starGraph (by omega))).mp hck.le
    obtain ⟨m, hm1, hm2, hiso⟩ :=
      iso_starGraph_or_subdividedStar_between_of_rainbowPreorder A.mem_H hk (by omega) hle₁ hle₂
    rcases (by omega : m = k ∨ m = k + 1) with rfl | rfl
    · exact hkc.ne' ((toHClass_eq_starGraph_iff A.mem_H hk).mpr hiso)
    · exact hck.ne ((toHClass_eq_starGraph_iff A.mem_H (by omega)).mpr hiso)

/-- The $\equiv$-equivalence class of $P_5$ in $\mathcal{H}$ is the singleton $\{P_5\}$. -/
theorem rainbowEquiv_pathGraph_five_iff {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : IsInFamilyH H) :
    RainbowEquiv H (pathGraph 5) ↔ Nonempty (H ≃g pathGraph 5) := by
  refine ⟨fun heqv ↦ ?_, fun ⟨e⟩ ↦ RainbowEquiv.of_iso e⟩
  have hne1 : IsEmpty (H ≃g starGraph (0 : Fin 4)) := ⟨fun e ↦
    not_rainbowPreorder_pathGraph_five_starGraph (by omega : 2 ≤ 3)
      (heqv.2.trans (RainbowPreorder.of_isContained ⟨e.toCopy⟩))⟩
  have hne2 : IsEmpty (H ≃g subdividedStar 3) := ⟨fun e ↦
    not_rainbowPreorder_pathGraph_five_starGraph (by omega : 2 ≤ 3)
      ((heqv.2.trans (RainbowPreorder.of_isContained ⟨e.toCopy⟩)).trans
        (rainbowPreorder_subdividedStar_starGraph (by omega)))⟩
  exact iso_pathGraph_five_of_rainbowPreorder_pathGraph_five hH hne1 hne2 heqv.1

/-- In $(\mathcal{H}/\!\equiv, \le)$, the equivalence class of $P_5$ consists precisely of graphs in
$\mathcal{H}$ isomorphic to $P_5$. -/
theorem toHClass_eq_pathGraph_five_iff {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : IsInFamilyH H) :
    toHClass H hH = toHClass (pathGraph 5) (isInFamilyH_pathGraph (by omega)) ↔
      Nonempty (H ≃g pathGraph 5) := by
  rw [toHClass_eq_toHClass_iff]
  exact rainbowEquiv_pathGraph_five_iff hH

/-- The $\equiv$-equivalence class of $C_3$ in $\mathcal{H}$ is the singleton $\{C_3\}$. -/
theorem rainbowEquiv_cycleGraph_three_iff {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : IsInFamilyH H) :
    RainbowEquiv H (cycleGraph 3) ↔ Nonempty (H ≃g cycleGraph 3) := by
  refine ⟨fun heqv ↦ ?_, fun ⟨e⟩ ↦ RainbowEquiv.of_iso e⟩
  have hne1 : IsEmpty (H ≃g starGraph (0 : Fin 4)) := ⟨fun e ↦
    not_isAcyclic_cycleGraph (by omega : 3 ≤ 3)
      (isTree_of_rainbowPreorder_isTree (isInFamilyH_cycleGraph (by omega))
        (isInFamilyH_starGraph (by omega)) (isTree_starGraph 0)
        (heqv.2.trans (RainbowPreorder.of_isContained ⟨e.toCopy⟩))).isAcyclic⟩
  have hne2 : IsEmpty (H ≃g subdividedStar 3) := ⟨fun e ↦
    not_isAcyclic_cycleGraph (by omega : 3 ≤ 3)
      (isTree_of_rainbowPreorder_isTree (isInFamilyH_cycleGraph (by omega))
        (isInFamilyH_subdividedStar (by omega)) (isTree_subdividedStar 3)
        (heqv.2.trans (RainbowPreorder.of_isContained ⟨e.toCopy⟩))).isAcyclic⟩
  exact iso_cycleGraph_three_of_rainbowPreorder_cycleGraph_three hH hne1 hne2 heqv.1

/-- In $(\mathcal{H}/\!\equiv, \le)$, the equivalence class of $C_3$ consists precisely of graphs in
$\mathcal{H}$ isomorphic to $C_3$. -/
theorem toHClass_eq_cycleGraph_three_iff {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : IsInFamilyH H) :
    toHClass H hH = toHClass (cycleGraph 3) (isInFamilyH_cycleGraph (by omega)) ↔
      Nonempty (H ≃g cycleGraph 3) := by
  rw [toHClass_eq_toHClass_iff]
  exact rainbowEquiv_cycleGraph_three_iff hH

/-- The immediate successors (`CovBy`) of the minimum element $\{K_{1,3}, K_{1,3}^+\}$ in
$(\mathcal{H}/\!\equiv, \le)$ are precisely $\{K_{1,4}, K_{1,4}^+\}$, $\{P_5\}$, and $\{C_3\}$. -/
theorem covBy_toHClass_starGraph_three_iff (c : HClass) :
    toHClass (starGraph (0 : Fin 4)) (isInFamilyH_starGraph (by omega)) ⋖ c ↔
      c = toHClass (starGraph (0 : Fin 5)) (isInFamilyH_starGraph (by omega)) ∨
      c = toHClass (pathGraph 5) (isInFamilyH_pathGraph (by omega)) ∨
      c = toHClass (cycleGraph 3) (isInFamilyH_cycleGraph (by omega)) := by
  let m := toHClass (starGraph (0 : Fin 4)) (isInFamilyH_starGraph (by omega))
  let k4 := toHClass (starGraph (0 : Fin 5)) (isInFamilyH_starGraph (by omega))
  let p5 := toHClass (pathGraph 5) (isInFamilyH_pathGraph (by omega))
  let c3 := toHClass (cycleGraph 3) (isInFamilyH_cycleGraph (by omega))
  change m ⋖ c ↔ c = k4 ∨ c = p5 ∨ c = c3
  have hm_lt_p5 : m < p5 := by
    refine lt_of_le_not_ge (isLeast_toHClass_starGraph_three.2 (Set.mem_univ _)) fun hge ↦ ?_
    rw [toHClass_le_toHClass_iff] at hge
    exact not_rainbowPreorder_pathGraph_five_starGraph (by omega : 2 ≤ 3) hge
  have hm_lt_c3 : m < c3 := by
    refine lt_of_le_not_ge (isLeast_toHClass_starGraph_three.2 (Set.mem_univ _)) fun hge ↦ ?_
    rw [toHClass_le_toHClass_iff] at hge
    exact not_isAcyclic_cycleGraph (by omega : 3 ≤ 3)
      (isTree_of_rainbowPreorder_isTree (isInFamilyH_cycleGraph (by omega))
        (isInFamilyH_starGraph (by omega)) (isTree_starGraph 0) hge).isAcyclic
  have hnot_min_of_lt : ∀ (A : HGraph), m < toHClass A.graph A.mem_H →
      IsEmpty (A.graph ≃g starGraph (0 : Fin 4)) ∧
      IsEmpty (A.graph ≃g subdividedStar 3) := by
    intro A hmA
    refine ⟨⟨fun e ↦ hmA.ne' ((toHClass_eq_starGraph_iff A.mem_H (by omega)).mpr (Or.inl ⟨e⟩))⟩,
      ⟨fun e ↦ hmA.ne' ((toHClass_eq_starGraph_iff A.mem_H (by omega)).mpr (Or.inr ⟨e⟩))⟩⟩
  constructor
  · intro hcov
    obtain ⟨A, rfl⟩ := HClass.exists_rep c
    obtain ⟨hne1, hne2⟩ := hnot_min_of_lt A hcov.1
    rcases rainbowPreorder_starFour_or_pathFive_or_cycleThree A.mem_H hne1 hne2 with h1 | h2 | h3
    · have hk4A : k4 ≤ toHClass A.graph A.mem_H :=
        (toHClass_le_toHClass_iff (isInFamilyH_starGraph (by omega)) A.mem_H).mpr h1
      left
      exact (lt_or_eq_of_le hk4A).elim
        (fun hlt ↦ False.elim (hcov.2 (covBy_toHClass_starGraph_succ (k := 3) (by omega)).1 hlt))
        Eq.symm
    · have hp5A : p5 ≤ toHClass A.graph A.mem_H :=
        (toHClass_le_toHClass_iff (isInFamilyH_pathGraph (by omega)) A.mem_H).mpr h2
      right; left
      exact (lt_or_eq_of_le hp5A).elim (fun hlt ↦ False.elim (hcov.2 hm_lt_p5 hlt)) Eq.symm
    · have hc3A : c3 ≤ toHClass A.graph A.mem_H :=
        (toHClass_le_toHClass_iff (isInFamilyH_cycleGraph (by omega)) A.mem_H).mpr h3
      right; right
      exact (lt_or_eq_of_le hc3A).elim (fun hlt ↦ False.elim (hcov.2 hm_lt_c3 hlt)) Eq.symm
  · rintro (rfl | rfl | rfl)
    · exact covBy_toHClass_starGraph_succ (k := 3) (by omega)
    · refine ⟨hm_lt_p5, fun x hmx hxp ↦ ?_⟩
      obtain ⟨A, rfl⟩ := HClass.exists_rep x
      obtain ⟨hne1, hne2⟩ := hnot_min_of_lt A hmx
      have hle : RainbowPreorder A.graph (pathGraph 5) :=
        (toHClass_le_toHClass_iff A.mem_H (isInFamilyH_pathGraph (by omega))).mp hxp.le
      exact hxp.ne ((toHClass_eq_pathGraph_five_iff A.mem_H).mpr
        (iso_pathGraph_five_of_rainbowPreorder_pathGraph_five A.mem_H hne1 hne2 hle))
    · refine ⟨hm_lt_c3, fun x hmx hxc ↦ ?_⟩
      obtain ⟨A, rfl⟩ := HClass.exists_rep x
      obtain ⟨hne1, hne2⟩ := hnot_min_of_lt A hmx
      have hle : RainbowPreorder A.graph (cycleGraph 3) :=
        (toHClass_le_toHClass_iff A.mem_H (isInFamilyH_cycleGraph (by omega))).mp hxc.le
      exact hxc.ne ((toHClass_eq_cycleGraph_three_iff A.mem_H).mpr
        (iso_cycleGraph_three_of_rainbowPreorder_cycleGraph_three A.mem_H hne1 hne2 hle))

/-- The three immediate successors `{K_{1,4}, K_{1,4}^+}`, `{P_5}`, and `{C_3}` of the minimum
element in `HClass` are pairwise distinct. -/
theorem hclass_covBy_min_pairwise_ne :
    let k4 := toHClass (starGraph (0 : Fin 5)) (isInFamilyH_starGraph (by omega))
    let p5 := toHClass (pathGraph 5) (isInFamilyH_pathGraph (by omega))
    let c3 := toHClass (cycleGraph 3) (isInFamilyH_cycleGraph (by omega))
    k4 ≠ p5 ∧ k4 ≠ c3 ∧ p5 ≠ c3 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e⟩ := (toHClass_eq_pathGraph_five_iff (isInFamilyH_starGraph (by omega))).mp h
    have hdeg := e.maxDegree_eq
    have h1 : (starGraph (0 : Fin 5)).maxDegree = 4 := by decide
    have h2 : (pathGraph 5).maxDegree = 2 := by decide
    omega
  · obtain ⟨e⟩ := (toHClass_eq_cycleGraph_three_iff (isInFamilyH_starGraph (by omega))).mp h
    have hc := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_fin] at hc
    omega
  · obtain ⟨e⟩ := (toHClass_eq_cycleGraph_three_iff (isInFamilyH_pathGraph (by omega))).mp h
    have hc := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_fin] at hc
    omega

/-! ### 2. Section 4 Remarks and Invariant Sharpness -/

/-- No cycle $C_k$ ($k \ge 3$) satisfies $C_k \le T$ when $T \in \mathcal{H}$ is a tree. -/
theorem not_rainbowPreorder_cycleGraph_of_isTree {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT_H : IsInFamilyH T) (hT : T.IsTree) {k : ℕ} (hk : 3 ≤ k) :
    ¬ RainbowPreorder (cycleGraph k) T := fun h ↦
  not_isAcyclic_cycleGraph hk
    (isTree_of_rainbowPreorder_isTree (isInFamilyH_cycleGraph hk) hT_H hT h).isAcyclic

/-- For any $H \in \mathcal{H}$ (in particular, any tree $T \in \mathcal{H}$), if $H \le C_k$
($k \ge 3$), then $\Delta(H) \le 3$, $H$ has at most two vertices of degree at least `3`, and any
two distinct vertices of degree at least `3` are adjacent. -/
theorem rainbowPreorder_cycleGraph_branch_bounds {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hH : IsInFamilyH H) {k : ℕ} (hk : 3 ≤ k)
    (hle : RainbowPreorder H (cycleGraph k)) :
    H.maxDegree ≤ 3 ∧
    (Finset.univ.filter fun v : W ↦ 3 ≤ H.degree v).card ≤ 2 ∧
    ∀ u v : W, u ≠ v → 3 ≤ H.degree u → 3 ≤ H.degree v → H.Adj u v := by
  have hC_deg : (cycleGraph k).maxDegree = 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    refine le_antisymm ?_ ?_
    · exact (cycleGraph (m + 3)).maxDegree_le_of_forall_degree_le 2 fun v ↦
        (cycleGraph_degree_three_le).le
    · rw [← cycleGraph_degree_three_le (n := m) (v := 0)]
      exact (cycleGraph (m + 3)).degree_le_maxDegree 0
  have hmax3 : H.maxDegree ≤ 3 := by
    have := maxDegree_le_add_one_of_rainbowPreorder hH (isInFamilyH_cycleGraph hk) hle
    omega
  refine ⟨hmax3, ?_, ?_⟩
  · by_cases h3 : H.maxDegree = 3
    · have hsub : (Finset.univ.filter fun v : W ↦ 3 ≤ H.degree v) ⊆
          (Finset.univ.filter fun v : W ↦ H.degree v = H.maxDegree) := by
        intro v hv
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨Finset.mem_univ v, le_antisymm (H.degree_le_maxDegree v) (h3 ▸ hv.2)⟩
      have hcard := card_maxDegree_verts_le_two_of_rainbowPreorder hH (isInFamilyH_cycleGraph hk)
        hle (by omega)
      exact (Finset.card_le_card hsub).trans hcard
    · have hempty : (Finset.univ.filter fun v : W ↦ 3 ≤ H.degree v) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        have := H.degree_le_maxDegree v
        omega
      rw [hempty]; exact Nat.zero_le 2
  · intro u v huv hu hv
    have hu' : H.degree u = (cycleGraph k).maxDegree + 1 := by
      have := H.degree_le_maxDegree u; omega
    have hv' : H.degree v = (cycleGraph k).maxDegree + 1 := by
      have := H.degree_le_maxDegree v; omega
    exact adj_of_degree_eq_maxDegree_add_one_of_rainbowPreorder hH (isInFamilyH_cycleGraph hk)
      hle huv hu' hv'

/-- For integers $k \ge 6$ and $3 \le l \le k - 3$, $P_k \not\le C_l$ in the rainbow-forbidden
preorder. -/
theorem not_rainbowPreorder_pathGraph_cycleGraph_of_le_sub_three {k l : ℕ}
    (hk : 6 ≤ k) (hl : 3 ≤ l) (hlk : l ≤ k - 3) :
    ¬ RainbowPreorder (pathGraph k) (cycleGraph l) := fun h ↦ by
  have hE := card_edgeFinset_le_add_one_of_rainbowPreorder
    (isInFamilyH_pathGraph (by omega)) (isInFamilyH_cycleGraph hl) h
  have hEP : (pathGraph k).edgeFinset.card = k - 1 := by
    have ht := (isTree_pathGraph (n := k).mpr (by omega)).card_edgeFinset
    rw [Fintype.card_fin] at ht; omega
  have hEC : (cycleGraph l).edgeFinset.card = l := card_edgeFinset_cycleGraph hl
  omega

/-- The spider $S_{2,2,1}$ does not precede $C_3$ in the rainbow-forbidden preorder. -/
theorem not_rainbowPreorder_spider221_cycleGraph_three :
    ¬ RainbowPreorder (spiderGraph 2 2 1) (cycleGraph 3) := fun h ↦ by
  have hE := card_edgeFinset_le_add_one_of_rainbowPreorder isInFamilyH_spider221
    (isInFamilyH_cycleGraph (by omega)) h
  have hES : (spiderGraph 2 2 1).edgeFinset.card = 5 := card_edgeFinset_spiderGraph 2 2 1
  have hEC : (cycleGraph 3).edgeFinset.card = 3 := card_edgeFinset_cycleGraph (by omega)
  omega

/-- The spider $S_{3,1,1}$ does not precede $C_3$ in the rainbow-forbidden preorder. -/
theorem not_rainbowPreorder_spider311_cycleGraph_three :
    ¬ RainbowPreorder (spiderGraph 3 1 1) (cycleGraph 3) := fun h ↦ by
  have hE := card_edgeFinset_le_add_one_of_rainbowPreorder isInFamilyH_spider311
    (isInFamilyH_cycleGraph (by omega)) h
  have hES : (spiderGraph 3 1 1).edgeFinset.card = 5 := card_edgeFinset_spiderGraph 3 1 1
  have hEC : (cycleGraph 3).edgeFinset.card = 3 := card_edgeFinset_cycleGraph (by omega)
  omega

/-- The pair $(S_{2,2,1}, C_4)$ satisfies $S_{2,2,1} \le C_4$ while attaining equality in all
three edge, vertex, and maximum-degree invariant bounds. -/
theorem invariants_sharpness_spider221_cycleGraph_four :
    RainbowPreorder (spiderGraph 2 2 1) (cycleGraph 4) ∧
    Fintype.card (Option (Σ i : Fin 3, Fin (![2, 2, 1] i))) = Fintype.card (Fin 4) + 2 ∧
    (spiderGraph 2 2 1).edgeFinset.card = (cycleGraph 4).edgeFinset.card + 1 ∧
    (spiderGraph 2 2 1).maxDegree = (cycleGraph 4).maxDegree + 1 := by
  refine ⟨rainbowPreorder_spider221_cycleGraph (by omega), ?_, ?_, ?_⟩
  · rw [card_verts_spiderGraph 2 2 1, Fintype.card_fin]
  · have hES : (spiderGraph 2 2 1).edgeFinset.card = 5 := card_edgeFinset_spiderGraph 2 2 1
    have hEC : (cycleGraph 4).edgeFinset.card = 4 := card_edgeFinset_cycleGraph (by omega)
    omega
  · have hDS : (spiderGraph 2 2 1).maxDegree = 3 := by
      refine le_antisymm ?_ ?_
      · refine (spiderGraph 2 2 1).maxDegree_le_of_forall_degree_le 3 fun v ↦ ?_
        rcases v with _ | ⟨i, j⟩
        · rw [SimpleGraph.degree_spiderGraph_none (fun i ↦ by fin_cases i <;> decide),
            Fintype.card_fin]
        · rw [SimpleGraph.degree_spiderGraph_some]
          by_cases h : j.val + 1 = ![2, 2, 1] i <;> simp [h]
      · have h0 : (spiderGraph 2 2 1).degree none = 3 := by
          rw [SimpleGraph.degree_spiderGraph_none (fun i ↦ by fin_cases i <;> decide),
            Fintype.card_fin]
        exact h0.ge.trans ((spiderGraph 2 2 1).degree_le_maxDegree none)
    have hDC : (cycleGraph 4).maxDegree = 2 := by decide
    omega

/-- Joint non-vacuity sanity witness on `HClass`: `IsInFamilyH`, `IsLeast`, `CovBy`, and strict
order inequalities hold simultaneously on concrete domain graphs ($K_{1,3} < K_{1,4} \lessdot
K_{1,5}$ and $K_{1,3} < S_{2,2,1} \le C_4$). -/
theorem hclass_poset_joint_witness :
    let m := toHClass (starGraph (0 : Fin 4)) (isInFamilyH_starGraph (by omega))
    let k4 := toHClass (starGraph (0 : Fin 5)) (isInFamilyH_starGraph (by omega))
    let k5 := toHClass (starGraph (0 : Fin 6)) (isInFamilyH_starGraph (by omega))
    let s221 := toHClass (spiderGraph 2 2 1) isInFamilyH_spider221
    let c4 := toHClass (cycleGraph 4) (isInFamilyH_cycleGraph (by omega))
    m ≤ s221 ∧ m < k4 ∧ k4 ⋖ k5 ∧ s221 ≤ c4 ∧ s221 ≠ c4 := by
  refine ⟨?_, ?_, covBy_toHClass_starGraph_succ (k := 4) (by omega), ?_, ?_⟩
  · exact isLeast_toHClass_starGraph_three.2 (Set.mem_univ _)
  · exact (covBy_toHClass_starGraph_succ (k := 3) (by omega)).1
  · exact (toHClass_le_toHClass_iff isInFamilyH_spider221
      (isInFamilyH_cycleGraph (by omega))).mpr (rainbowPreorder_spider221_cycleGraph (by omega))
  · intro heq
    rw [toHClass_eq_toHClass_iff, SimpleGraph.rainbowEquiv_iff] at heq
    exact not_isAcyclic_cycleGraph (by omega : 3 ≤ 4)
      (isTree_of_rainbowPreorder_isTree (isInFamilyH_cycleGraph (by omega))
        isInFamilyH_spider221 (isTree_spiderGraph _) heq.2).isAcyclic

end Papers.arxiv_2502_00667
