module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. B. Alkalaev, Semyon Mandrygin,
   "Multipoint conformal integrals in $D$ dimensions. Part II: Polygons and basis functions",
   arXiv:2507.01904 (v2), https://arxiv.org/abs/2507.01904. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01904.BoxPentagon
public import Papers.arxiv_2507_01904.Hexagon

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Basic

/-!
# Functional Independence for $n \le D + 2$ and Horn Convergence Domains

Formalizes the v2 additions in Sections 1, 2.1, 3.4.1, and 4 of Alkalaev and Mandrygin
(`arXiv:2507.01904v2`, `Arxiv_4.tex`): functional independence for $n \le D + 2$, symmetric-group
generation, universal vanishing $\Delta_q^{\langle ijk\rangle} = 0$, Horn limits, explicit box
radii / Appell $F_4$ convergence boundary, and pentagon/hexagon convergence indices.
-/

public section

namespace Papers.arxiv_2507_01904

open Filter SpecialFunctions Polynomial
open scoped Topology

private theorem tendsto_finset_prod' {ι α M : Type*} [TopologicalSpace M] [CommMonoid M]
    [ContinuousMul M] (s : Finset ι) {l : Filter α} {f : ι → α → M} {g : ι → M}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, g i)) := by
  classical induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {x : ℝ} (hx : x ≠ 0)
    (e : ι → ℤ) : (∏ i ∈ s, x ^ (e i)) = x ^ (∑ i ∈ s, e i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ hx, ih]

private theorem sym2_ne_of_ne_left {α : Type*} {a b c d : α} (hac : a ≠ c) (had : a ≠ d) :
    s(a, b) ≠ s(c, d) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hac h1; exact had h1]

private theorem sym2_ne_of_ne_right {α : Type*} {a b c d : α} (hbc : b ≠ c) (hbd : b ≠ d) :
    s(a, b) ≠ s(c, d) := by rw [Sym2.eq_swap]; exact sym2_ne_of_ne_left hbc hbd

private theorem sub_ite_eq_of_disjoint {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : Disjoint s t) (e : α) :
    (if e ∈ s then (1 : ℤ) else 0) - (if e ∈ t then 1 else 0) =
      if e ∈ s then 1 else if e ∈ t then -1 else 0 := by
  by_cases hs : e ∈ s
  · simp [hs, Finset.disjoint_left.mp h hs]
  · by_cases ht : e ∈ t <;> simp [hs, ht]

private theorem sum_ite_two {α : Type*} [DecidableEq α] {x y z : α} (hxy : x ≠ y) :
    (if x = z then (1 : ℤ) else 0) + (if y = z then 1 else 0) =
      if z ∈ ({x, y} : Finset α) then 1 else 0 := by
  by_cases hx : x = z <;> by_cases hy : y = z <;> simp_all [eq_comm]

private theorem sum_ite_three {α : Type*} [DecidableEq α] {x y w z : α}
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) :
    (if x = z then (1 : ℤ) else 0) + (if y = z then 1 else 0) + (if w = z then 1 else 0) =
      if z ∈ ({x, y, w} : Finset α) then 1 else 0 := by
  by_cases hx : x = z <;> by_cases hy : y = z <;> by_cases hw : w = z <;> simp_all [eq_comm]

private theorem transianicEdgeIndex_eq_zero {n : ℕ} {d : CrossRatioDiagram n}
    {e : Sym2 (Fin n)} (hg : e ∉ d.greenEdges) (ho : e ∉ d.orangeEdges) :
    transianicEdgeIndex d e = 0 := by
  rw [transianicEdgeIndex_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hg,
    ite_eq_right_iff.mpr fun h ↦ absurd h ho]

/-! ### 1. Sharp Functional Independence up to `n ≤ D + 2` (`Arxiv_4.tex:362-363`, `f1`) -/

section FunctionalIndependenceAddTwo

private theorem delta_quad_eq {n : ℕ} {i₁ i₂ i₃ i₄ a b : Fin n}
    (hd : (CrossRatioDiagram.quad i₁ i₂ i₃ i₄).IsValid) :
    (if s(i₁, i₂) = s(a, b) then (1 : ℤ) else 0) + (if s(i₃, i₄) = s(a, b) then 1 else 0) -
      (if s(i₁, i₃) = s(a, b) then 1 else 0) - (if s(i₂, i₄) = s(a, b) then 1 else 0) =
        transianicEdgeIndex (.quad i₁ i₂ i₃ i₄) s(a, b) := by
  obtain ⟨h12, h13, h14, _, _, _⟩ := (CrossRatioDiagram.isValid_quad_iff _ _ _ _).mp hd
  rw [transianicEdgeIndex_apply,
    ← sub_ite_eq_of_disjoint (CrossRatioDiagram.disjoint_greenEdges_orangeEdges_of_isValid hd),
    CrossRatioDiagram.greenEdges_quad, CrossRatioDiagram.orangeEdges_quad, sub_sub,
    sum_ite_two (sym2_ne_of_ne_left h13 h14), sum_ite_two (sym2_ne_of_ne_left h12 h14)]

private theorem delta_cubic_eq {n : ℕ} {j₁ j₂ j₃ j₄ j₅ a b : Fin n}
    (hd : (CrossRatioDiagram.cubic j₁ j₂ j₃ j₄ j₅).IsValid) :
    (if s(j₁, j₂) = s(a, b) then (1 : ℤ) else 0) + (if s(j₂, j₃) = s(a, b) then 1 else 0) +
      (if s(j₄, j₅) = s(a, b) then 1 else 0) - (if s(j₁, j₃) = s(a, b) then 1 else 0) -
      (if s(j₂, j₄) = s(a, b) then 1 else 0) - (if s(j₂, j₅) = s(a, b) then 1 else 0) =
        transianicEdgeIndex (.cubic j₁ j₂ j₃ j₄ j₅) s(a, b) := by
  obtain ⟨h12, h13, h14, h15, _, h24, h25, _, _, h45⟩ :=
    (CrossRatioDiagram.isValid_cubic_iff _ _ _ _ _).mp hd
  rw [transianicEdgeIndex_apply,
    ← sub_ite_eq_of_disjoint (CrossRatioDiagram.disjoint_greenEdges_orangeEdges_of_isValid hd),
    CrossRatioDiagram.greenEdges_cubic, CrossRatioDiagram.orangeEdges_cubic, sub_sub, sub_sub,
    ← add_assoc, sum_ite_three (sym2_ne_of_ne_left h12 h13) (sym2_ne_of_ne_left h14 h15)
      (sym2_ne_of_ne_left h24 h25), sum_ite_three (sym2_ne_of_ne_left h12 h14)
      (sym2_ne_of_ne_left h12 h15) (sym2_ne_of_ne_right h24.symm h45)]

/-- Sharp functional independence of `algCrossRatios n t` for $n \le D + 2$ on injective
configurations in $\mathbb{R}^D$ (`Arxiv_4.tex:362-363`, Footnote `f1`). -/
theorem functionalIndependence_algCrossRatios_of_le_add_two {D n : ℕ} (hn : n ≤ D + 2)
    (t : OrderedTriple n) (α : Fin (algCrossRatios n t).length → ℤ)
    (hrel : ∀ x : Fin n → EuclideanSpace ℝ (Fin D), Function.Injective x →
      (∏ p : Fin (algCrossRatios n t).length, ((algCrossRatios n t)[p].eval x) ^ (α p)) = 1) :
    ∀ p, α p = 0 := by
  by_cases hn4 : n ≤ 3
  · intro p; have hlen : (algCrossRatios n t).length = 0 := by
      rw [length_algCrossRatios, show n - 3 = 0 by omega]; simp
    have := p.isLt; omega
  have hD_pos : 0 < D := by omega
  refine (Fintype.linearIndependent_iff.mp (crossRatioExponentVec_linearIndependent n t)) α ?_
  funext e; rw [Finset.sum_apply, Pi.zero_apply]; induction e using Sym2.ind with | _ a b =>
  by_cases hab : a = b
  · subst hab; refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hd := isValid_of_mem_algCrossRatios (List.getElem_mem p.isLt)
    simp only [Fin.getElem_fin]
    rw [Pi.smul_apply, smul_eq_mul, transianicEdgeIndex_eq_zero
      (fun hg ↦ CrossRatioDiagram.not_isDiag_of_mem_greenEdges_of_isValid hd hg (by simp))
      (fun ho ↦ CrossRatioDiagram.not_isDiag_of_mem_orangeEdges_of_isValid hd ho (by simp)),
      mul_zero]
  · have hcard_S : Fintype.card {r : Fin n // r ≠ a ∧ r ≠ b} = n - 2 := by
      rw [Fintype.card_subtype, show Finset.univ.filter (fun r : Fin n ↦ r ≠ a ∧ r ≠ b) =
          Finset.univ \ ({a, b} : Finset (Fin n)) from by ext r; simp,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hab]
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
      (by rw [hcard_S, Fintype.card_fin]; omega :
        Fintype.card {r : Fin n // r ≠ a ∧ r ≠ b} ≤ Fintype.card (Fin D))
    let k₀ : Fin D := ⟨0, hD_pos⟩
    let unitVec (k : Fin D) : EuclideanSpace ℝ (Fin D) :=
      WithLp.toLp 2 (fun j : Fin D ↦ if j = k then (1 : ℝ) else 0)
    have hinner (k₁ k₂ : Fin D) :
        inner ℝ (unitVec k₁) (unitVec k₂) = if k₁ = k₂ then 1 else 0 := by
      rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, unitVec]
      split_ifs with h
      · subst h; rw [Finset.sum_eq_single k₁] <;> simp
      · exact Finset.sum_eq_zero fun j _ ↦ by split_ifs with h1 h2 <;> simp_all
    have hnorm (k : Fin D) : ‖unitVec k‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    let cfg (ε : ℝ) (r : Fin n) : EuclideanSpace ℝ (Fin D) :=
      if h1 : r = a then 0 else if h2 : r = b then ε • unitVec k₀ else unitVec (emb ⟨r, h1, h2⟩)
    let baseSq (ε : ℝ) (u v : Fin n) : ℝ :=
      if s(u, v) = s(a, b) then 1 else sqDist (cfg ε) u v
    have hba : b ≠ a := Ne.symm hab
    have hsq_ab (ε : ℝ) : sqDist (cfg ε) a b = ε ^ 2 := by
      rw [sqDist_apply, show cfg ε a = 0 by simp [cfg],
        show cfg ε b = ε • unitVec k₀ by simp [cfg, hba], zero_sub, norm_neg, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, hnorm, mul_one]
    have hcfg_eq {ε : ℝ} (hε : |ε| < 1) {u v : Fin n} (huv : u ≠ v)
        (heq : cfg ε u = cfg ε v) : s(u, v) = s(a, b) := by
      have hunit0 {k : Fin D} : unitVec k ≠ 0 := fun h ↦ by
        have := hnorm k; rw [h, norm_zero] at this; norm_num at this
      have hsmul {r : Fin D} (h : ε • unitVec k₀ = unitVec r) : False := by
        have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2) h
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm, hnorm, mul_one] at h1
        nlinarith [abs_nonneg ε, sq_abs ε]
      by_cases hua : u = a <;> by_cases hub : u = b <;>
        by_cases hva : v = a <;> by_cases hvb : v = b
      all_goals try exact absurd (hua.trans hva.symm) huv
      all_goals try exact absurd (hub.trans hvb.symm) huv
      all_goals try exact absurd (hua.symm.trans hub) hab
      all_goals try exact absurd (hva.symm.trans hvb) hab
      · rw [hua, hvb]
      · simp only [cfg, hua, ↓reduceDIte, hva, hvb] at heq; exact absurd heq.symm hunit0
      · rw [hub, hva, Sym2.eq_swap]
      · simp only [cfg, hub, hba, ↓reduceDIte, hva, hvb] at heq; exact absurd heq hsmul
      · simp only [cfg, hua, hub, ↓reduceDIte, hva] at heq; exact absurd heq hunit0
      · simp only [cfg, hua, hub, ↓reduceDIte, hvb, hba] at heq; exact absurd heq.symm hsmul
      · simp only [cfg, hua, hub, ↓reduceDIte, hva, hvb] at heq
        have h1 := congrArg (inner ℝ (unitVec (emb ⟨u, hua, hub⟩))) heq
        rw [hinner, hinner, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
        by_cases hij : emb ⟨u, hua, hub⟩ = emb ⟨v, hva, hvb⟩
        · exact absurd (congrArg Subtype.val (emb.injective hij)) huv
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij] at h1; norm_num at h1
    have hbase_pos {ε : ℝ} (hε : |ε| < 1) {u v : Fin n} (huv : u ≠ v) :
        0 < baseSq ε u v := by
      by_cases hs : s(u, v) = s(a, b)
      · dsimp only [baseSq]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
        exact zero_lt_one
      · rw [show baseSq ε u v = sqDist (cfg ε) u v from ite_eq_right_iff.mpr fun h ↦ absurd h hs,
          sqDist_apply, sq_pos_iff, norm_ne_zero_iff, sub_ne_zero]
        exact fun heq ↦ hs (hcfg_eq hε huv heq)
    have hcfg_inj {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) : Function.Injective (cfg ε) := by
      intro u v heq; by_contra huv
      have hs := hcfg_eq (abs_lt.mpr ⟨by linarith [hε.1], by linarith [hε.2]⟩) huv heq
      have h0 : sqDist (cfg ε) u v = 0 := by simp [sqDist_apply, heq]
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [rw [hsq_ab] at h0; rw [sqDist_comm, hsq_ab] at h0] <;> linarith [sq_pos_of_pos hε.1]
    let baseEval (d : CrossRatioDiagram n) (ε : ℝ) : ℝ := match d with
      | .quad i₁ i₂ i₃ i₄ => (baseSq ε i₁ i₂ * baseSq ε i₃ i₄) / (baseSq ε i₁ i₃ * baseSq ε i₂ i₄)
      | .cubic j₁ j₂ j₃ j₄ j₅ => (baseSq ε j₁ j₂ * baseSq ε j₂ j₃ * baseSq ε j₄ j₅) /
          (baseSq ε j₁ j₃ * baseSq ε j₂ j₄ * baseSq ε j₂ j₅)
    have hbaseEval0_pos {d : CrossRatioDiagram n} (hd : d.IsValid) : 0 < baseEval d 0 := by
      have hp {u v : Fin n} (huv : u ≠ v) := hbase_pos (by norm_num : |(0 : ℝ)| < 1) huv
      cases d with
      | quad i₁ i₂ i₃ i₄ =>
        obtain ⟨h12, h13, _, _, h24, h34⟩ := (CrossRatioDiagram.isValid_quad_iff _ _ _ _).mp hd
        exact div_pos (mul_pos (hp h12) (hp h34)) (mul_pos (hp h13) (hp h24))
      | cubic j₁ j₂ j₃ j₄ j₅ =>
        obtain ⟨h12, h13, _, _, h23, h24, h25, _, _, h45⟩ :=
          (CrossRatioDiagram.isValid_cubic_iff _ _ _ _ _).mp hd
        exact div_pos (mul_pos (mul_pos (hp h12) (hp h23)) (hp h45))
          (mul_pos (mul_pos (hp h13) (hp h24)) (hp h25))
    have heval_eq {d : CrossRatioDiagram n} (hd : d.IsValid) {ε : ℝ} (hε : ε ≠ 0) :
        d.eval (cfg ε) = (ε ^ 2) ^ (transianicEdgeIndex d s(a, b)) * baseEval d ε := by
      have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
      have hsq_fac {u v : Fin n} : sqDist (cfg ε) u v =
          (ε ^ 2) ^ (if s(u, v) = s(a, b) then (1 : ℤ) else 0) * baseSq ε u v := by
        by_cases hs : s(u, v) = s(a, b)
        · have heq : sqDist (cfg ε) u v = ε ^ 2 := by
            rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              [exact hsq_ab ε; (rw [sqDist_comm]; exact hsq_ab ε)]
          rw [heq]; dsimp only [baseSq]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h,
            ite_eq_left_iff.mpr fun h ↦ absurd hs h, zpow_one, mul_one]
        · dsimp only [baseSq]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs,
            ite_eq_right_iff.mpr fun h ↦ absurd h hs, zpow_zero, one_mul]
      cases d with
      | quad i₁ i₂ i₃ i₄ =>
        simp only [CrossRatioDiagram.eval_quad, quadCrossRatio_apply, baseEval, hsq_fac]
        rw [← delta_quad_eq hd, zpow_sub₀ hε2, zpow_sub₀ hε2, zpow_add₀ hε2]; ring
      | cubic j₁ j₂ j₃ j₄ j₅ =>
        simp only [CrossRatioDiagram.eval_cubic, cubicCrossRatio_apply, baseEval, hsq_fac]
        rw [← delta_cubic_eq hd, zpow_sub₀ hε2, zpow_sub₀ hε2, zpow_sub₀ hε2, zpow_add₀ hε2,
          zpow_add₀ hε2]; ring
    let K : ℤ := ∑ p, α p * transianicEdgeIndex (algCrossRatios n t)[p] s(a, b)
    let R (ε : ℝ) : ℝ := ∏ p, (baseEval (algCrossRatios n t)[p] ε) ^ (α p)
    have hR_eq (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) : (ε ^ 2) ^ K * R ε = 1 := by
      have hrel' := hrel (cfg ε) (hcfg_inj hε)
      have hfac (p : Fin (algCrossRatios n t).length) : ((algCrossRatios n t)[p].eval (cfg ε)) ^
          (α p) = (ε ^ 2) ^ (α p * transianicEdgeIndex (algCrossRatios n t)[p] s(a, b)) *
            (baseEval (algCrossRatios n t)[p] ε) ^ (α p) := by
        have hd := isValid_of_mem_algCrossRatios (List.getElem_mem p.isLt)
        simp only [Fin.getElem_fin] at hd ⊢
        rw [heval_eq hd hε.1.ne', mul_zpow, ← zpow_mul, mul_comm (α p)]
      rw [Finset.prod_congr rfl fun p _ ↦ hfac p, Finset.prod_mul_distrib,
        prod_zpow_eq_zpow_sum Finset.univ (pow_ne_zero 2 hε.1.ne')] at hrel'; exact hrel'
    have hR0_pos : 0 < R 0 := Finset.prod_pos fun p _ ↦
      zpow_pos (hbaseEval0_pos (isValid_of_mem_algCrossRatios (List.getElem_mem p.isLt))) _
    have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hIoo : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    have ht0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hcfg_cont (r : Fin n) : Continuous (fun ε : ℝ ↦ cfg ε r) := by
      by_cases h1 : r = a <;> by_cases h2 : r = b
      · exact absurd (h1.symm.trans h2) hab
      · simp only [cfg, h1, ↓reduceDIte]; exact continuous_const
      · simp only [cfg, h2, hba, ↓reduceDIte]; exact continuous_id.smul continuous_const
      · simp only [cfg, h1, h2, ↓reduceDIte]; exact continuous_const
    have hbaseSq_lim (u v : Fin n) :
        Tendsto (fun ε ↦ baseSq ε u v) (𝓝[>] 0) (𝓝 (baseSq 0 u v)) := by
      by_cases hs : s(u, v) = s(a, b)
      · dsimp only [baseSq]
        simp only [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
        exact tendsto_const_nhds
      · simp only [baseSq, hs, ↓reduceIte, sqDist_apply]
        exact tendsto_nhdsWithin_of_tendsto_nhds
          ((((hcfg_cont u).sub (hcfg_cont v)).norm.pow 2).tendsto 0)
    have hbaseEval_lim {d : CrossRatioDiagram n} (hd : d.IsValid) :
        Tendsto (fun ε ↦ baseEval d ε) (𝓝[>] 0) (𝓝 (baseEval d 0)) := by
      have hp {u v : Fin n} (huv : u ≠ v) := hbase_pos (by norm_num : |(0 : ℝ)| < 1) huv
      cases d with
      | quad i₁ i₂ i₃ i₄ =>
        obtain ⟨_, h13, _, _, h24, _⟩ := (CrossRatioDiagram.isValid_quad_iff _ _ _ _).mp hd
        exact ((hbaseSq_lim i₁ i₂).mul (hbaseSq_lim i₃ i₄)).div
          ((hbaseSq_lim i₁ i₃).mul (hbaseSq_lim i₂ i₄)) (mul_pos (hp h13) (hp h24)).ne'
      | cubic j₁ j₂ j₃ j₄ j₅ =>
        obtain ⟨_, h13, _, _, _, h24, h25, _, _, _⟩ :=
          (CrossRatioDiagram.isValid_cubic_iff _ _ _ _ _).mp hd
        exact (((hbaseSq_lim j₁ j₂).mul (hbaseSq_lim j₂ j₃)).mul (hbaseSq_lim j₄ j₅)).div
          (((hbaseSq_lim j₁ j₃).mul (hbaseSq_lim j₂ j₄)).mul (hbaseSq_lim j₂ j₅))
          (mul_pos (mul_pos (hp h13) (hp h24)) (hp h25)).ne'
    have hR_lim : Tendsto R (𝓝[>] 0) (𝓝 (R 0)) := tendsto_finset_prod' Finset.univ fun p _ ↦ by
      have hd := isValid_of_mem_algCrossRatios (List.getElem_mem p.isLt)
      exact (hbaseEval_lim hd).zpow₀ (α p) (Or.inl (hbaseEval0_pos hd).ne')
    have hK0 : K = 0 := by
      rcases lt_trichotomy K 0 with hlt | heq | hgt
      · lift (-K) to ℕ using (by omega) with k hk; have hk_pos : 0 < k := by omega
        have hmul : ∀ᶠ ε : ℝ in 𝓝[>] 0, (ε ^ 2) ^ k = R ε :=
          Eventually.mono hIoo fun ε hε ↦ by
            have h2 := congrArg (fun z ↦ (ε ^ 2) ^ (k : ℤ) * z) (hR_eq ε hε)
            rw [← mul_assoc, ← zpow_add₀ (pow_ne_zero 2 hε.1.ne'),
              show (k : ℤ) + K = 0 by omega, zpow_zero, one_mul, mul_one, zpow_natCast] at h2
            exact h2.symm
        have hp : Tendsto (fun ε : ℝ ↦ (ε ^ 2) ^ k) (𝓝[>] 0) (𝓝 0) := by
          simpa [hk_pos.ne'] using (ht0.pow 2).pow k
        exact absurd (tendsto_nhds_unique hR_lim (hp.congr' hmul)) hR0_pos.ne'
      · exact heq
      · lift K to ℕ using hgt.le with k; have hk_pos : 0 < k := by exact_mod_cast hgt
        have hp : Tendsto (fun ε : ℝ ↦ (ε ^ 2) ^ k) (𝓝[>] 0) (𝓝 0) := by
          simpa [hk_pos.ne'] using (ht0.pow 2).pow k
        have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, (ε ^ 2) ^ k * R ε = 1 := Eventually.mono hIoo fun ε hε ↦ by
          simpa [zpow_natCast] using hR_eq ε hε
        exact absurd (tendsto_nhds_unique (by simpa using hp.mul hR_lim)
          (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))) zero_ne_one
    simpa [K, Pi.smul_apply, smul_eq_mul, mul_comm] using hK0

end FunctionalIndependenceAddTwo

/-! ### 2. Symmetric-Group Generation (`Arxiv_4.tex:488`) -/

section SymmetricGeneration

private theorem swap_split {α : Type*} [DecidableEq α] {a m b : α} (ham : a ≠ m) (hmb : m ≠ b)
    (hab : a ≠ b) : Equiv.swap a b = Equiv.swap a m * Equiv.swap m b * Equiv.swap a m := by
  ext x; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  simp only [Equiv.swap_apply_def]; split_ifs with h1 h2 h3 <;> simp_all

/-- Any permutation in $\mathcal{S}_n$ ($n \ge 2$) is generated by $(1\,2)$ and $C_n$
(`Arxiv_4.tex:488`). -/
theorem closure_swap_cycShift_eq_top {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.closure ({Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, cycShift n} :
      Set (Equiv.Perm (Fin n))) = ⊤ := by
  have : NeZero n := ⟨by omega⟩
  let s₀ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  let H := Subgroup.closure ({s₀, cycShift n} : Set (Equiv.Perm (Fin n)))
  have hadj (i : Fin n) : Equiv.swap i (i + 1) ∈ H := by
    have hconj : (cycShift n ^ i.1) * s₀ * (cycShift n ^ i.1)⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem (H.pow_mem (Subgroup.subset_closure (by simp)) i.1)
        (Subgroup.subset_closure (by simp)))
        (H.inv_mem (H.pow_mem (Subgroup.subset_closure (by simp)) i.1))
    have hsw : (cycShift n ^ i.1) * s₀ =
        Equiv.swap ((cycShift n ^ i.1) ⟨0, by omega⟩) ((cycShift n ^ i.1) ⟨1, by omega⟩) *
          (cycShift n ^ i.1) := by
      simpa [s₀] using (Equiv.swap_mul_eq_mul_swap (cycShift n ^ i.1)
        ((cycShift n ^ i.1) ⟨0, by omega⟩) ((cycShift n ^ i.1) ⟨1, by omega⟩)).symm
    rwa [hsw, mul_inv_cancel_right,
      show (cycShift n ^ i.1) ⟨0, by omega⟩ = i from by
        rw [show (⟨0, by omega⟩ : Fin n) = 0 from rfl, cycShift_pow_apply, zero_add,
          Fin.ofNat_eq_cast, Fin.cast_val_eq_self],
      show (cycShift n ^ i.1) ⟨1, by omega⟩ = i + 1 from by
        rw [show (⟨1, by omega⟩ : Fin n) = 1 from Fin.ext (Nat.mod_eq_of_lt hn).symm,
          cycShift_pow_apply, Fin.ofNat_eq_cast, Fin.cast_val_eq_self, add_comm]] at hconj
  have hlt : ∀ d : ℕ, ∀ a b : Fin n, a < b → b.1 - a.1 ≤ d → Equiv.swap a b ∈ H := by
    intro d; induction d with
    | zero => intro a b hab _; exact absurd hab (by omega)
    | succ d ih =>
      intro a b hab hd; have hlt_ab : a.1 < b.1 := hab
      have ha1_lt : a.1 + 1 < n := by have := b.isLt; omega
      have ha1_eq : (a + 1 : Fin n).val = a.1 + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt ha1_lt]
      by_cases h1 : b.1 - a.1 ≤ 1
      · rw [show b = a + 1 from Fin.ext (by omega)]; exact hadj a
      · let m : Fin n := a + 1; have ham : a ≠ m := fun h ↦ by have := congrArg Fin.val h; omega
        have hmb : m ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
        rw [swap_split ham hmb hab.ne]
        exact H.mul_mem (H.mul_mem (hadj a)
          (ih m b (show m.1 < b.1 by omega) (by dsimp [m]; omega))) (hadj a)
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro σ ⟨a, b, hab, rfl⟩
  rcases lt_or_gt_of_ne hab with h | h
  · exact hlt (b.1 - a.1) a b h le_rfl
  · rw [Equiv.swap_comm a b]; exact hlt (a.1 - b.1) b a h le_rfl

end SymmetricGeneration

/-! ### 3. Convergence Index, Coefficient Ratios, and Horn Limit (`Arxiv_4.tex:1032-1074`) -/

section ConvergenceIndexAndHorn

/-- Dual cyclic interval weight sum along the $e$-th edge of the basis triangle `t`. -/
noncomputable def triangleEdgeDualSum (D : ℝ) {n : ℕ} (a : Fin n → ℝ)
    (t : OrderedTriple n) : Fin 3 → ℝ
  | 0 => cycIntervalDualSum D a t.i t.j
  | 1 => cycIntervalDualSum D a t.j t.k
  | 2 => cycIntervalDualSum D a t.k t.i

theorem triangleEdgeDualSum_def (D : ℝ) {n : ℕ} (a : Fin n → ℝ) (t : OrderedTriple n) :
    triangleEdgeDualSum D a t = fun e : Fin 3 ↦ match e with
      | 0 => cycIntervalDualSum D a t.i t.j | 1 => cycIntervalDualSum D a t.j t.k
      | 2 => cycIntervalDualSum D a t.k t.i := by funext e; fin_cases e <;> with_unfolding_all rfl
@[simp] theorem triangleEdgeDualSum_zero (D : ℝ) {n : ℕ} (a : Fin n → ℝ) (t : OrderedTriple n) :
    triangleEdgeDualSum D a t 0 = cycIntervalDualSum D a t.i t.j := by with_unfolding_all rfl
@[simp] theorem triangleEdgeDualSum_one (D : ℝ) {n : ℕ} (a : Fin n → ℝ) (t : OrderedTriple n) :
    triangleEdgeDualSum D a t 1 = cycIntervalDualSum D a t.j t.k := by with_unfolding_all rfl
@[simp] theorem triangleEdgeDualSum_two (D : ℝ) {n : ℕ} (a : Fin n → ℝ) (t : OrderedTriple n) :
    triangleEdgeDualSum D a t 2 = cycIntervalDualSum D a t.k t.i := by with_unfolding_all rfl

/-- Convergence index $\Delta_q^{\langle ijk \rangle}$ (`\eqref{coeff_ratios_4}`). -/
def convergenceIndex (n : ℕ) (t : OrderedTriple n) (q : Fin (algCrossRatios n t).length) : ℤ :=
  1 + (∑ e : Fin 3, transianicTriangleMatrix n t e q) -
    ∑ l ∈ Finset.univ \ t.toFinset, transianicVertexMatrix n t l q

theorem convergenceIndex_def (n : ℕ) (t : OrderedTriple n) : convergenceIndex n t = fun q ↦
    1 + (∑ e : Fin 3, transianicTriangleMatrix n t e q) -
      ∑ l ∈ Finset.univ \ t.toFinset, transianicVertexMatrix n t l q := by with_unfolding_all rfl
@[simp] theorem convergenceIndex_apply (n : ℕ) (t : OrderedTriple n)
    (q : Fin (algCrossRatios n t).length) : convergenceIndex n t q =
      1 + (∑ e : Fin 3, transianicTriangleMatrix n t e q) -
        ∑ l ∈ Finset.univ \ t.toFinset, transianicVertexMatrix n t l q := by with_unfolding_all rfl

private theorem chamberTriple_spec'' {n : ℕ} (t : OrderedTriple n) (s : Fin 3) :
    let u := (chamberTriple t s).1; let v := (chamberTriple t s).2.1
    let w := (chamberTriple t s).2.2
    v = vertexOfChamber t s ∧ u ∈ t.toFinset ∧ v ∈ t.toFinset ∧ w ∈ t.toFinset ∧
      u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  fin_cases s <;> simp [t.hij.ne, t.hik.ne, t.hjk.ne, t.hij.ne.symm, t.hik.ne.symm, t.hjk.ne.symm]

private theorem sum_sdiff_vertexIndex_eq_card {n : ℕ} (t : OrderedTriple n)
    (d : CrossRatioDiagram n) :
    (∑ l ∈ Finset.univ \ t.toFinset, transianicVertexIndex d l) =
      ((d.vertices \ t.toFinset).card : ℤ) := by
  simp_rw [transianicVertexIndex_apply]
  rw [← Finset.sum_filter (s := Finset.univ \ t.toFinset) (p := fun l ↦ l ∈ d.vertices)
    (f := fun _ ↦ (1 : ℤ)), show (Finset.univ \ t.toFinset).filter (fun l ↦ l ∈ d.vertices) =
      d.vertices \ t.toFinset from by ext x; simp [and_comm], Finset.sum_const, nsmul_eq_mul,
    mul_one]

private theorem pair_mem_triangleEdges {n : ℕ} (t : OrderedTriple n) {x y : Fin n}
    (hx : x ∈ t.toFinset) (hy : y ∈ t.toFinset) (hxy : x ≠ y) :
    s(x, y) ∈ ({s(t.i, t.j), s(t.j, t.k), s(t.k, t.i)} : Finset (Sym2 (Fin n))) := by
  simp only [OrderedTriple.mem_toFinset] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | exact Or.inl rfl | exact Or.inl Sym2.eq_swap |
      exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap) |
      exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr Sym2.eq_swap)

private theorem pair_not_mem_triangleEdges {n : ℕ} (t : OrderedTriple n) {x y : Fin n}
    (hy : y ∉ t.toFinset) :
    s(x, y) ∉ ({s(t.i, t.j), s(t.j, t.k), s(t.k, t.i)} : Finset (Sym2 (Fin n))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  rw [OrderedTriple.mem_toFinset] at hy
  tauto

private theorem sum_boole_comm {α : Type*} [DecidableEq α] (E S : Finset α) :
    (∑ e ∈ E, if e ∈ S then (1 : ℤ) else 0) = ∑ x ∈ S, if x ∈ E then (1 : ℤ) else 0 := by
  simp only [Finset.sum_boole]; congr 2; ext x; simp [and_comm]

private theorem sum_edgeIndex_triangleEdges {n : ℕ} (t : OrderedTriple n) {d : CrossRatioDiagram n}
    (hd : d.IsValid) :
    (∑ e : Fin 3, transianicEdgeIndex d (transianicTriangleEdge t e)) =
      (∑ g ∈ d.greenEdges,
        if g ∈ ({s(t.i, t.j), s(t.j, t.k), s(t.k, t.i)} : Finset (Sym2 (Fin n)))
          then (1 : ℤ) else 0) -
      (∑ o ∈ d.orangeEdges,
        if o ∈ ({s(t.i, t.j), s(t.j, t.k), s(t.k, t.i)} : Finset (Sym2 (Fin n)))
          then (1 : ℤ) else 0) := by
  have h1 : s(t.i, t.j) ∉ ({s(t.j, t.k), s(t.k, t.i)} : Finset (Sym2 (Fin n))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> [exact sym2_ne_of_ne_left t.hij.ne t.hik.ne h;
      exact sym2_ne_of_ne_right t.hjk.ne t.hij.ne.symm h]
  have hsum : ∀ f : Sym2 (Fin n) → ℤ, (∑ e : Fin 3, f (transianicTriangleEdge t e)) =
      ∑ e ∈ ({s(t.i, t.j), s(t.j, t.k), s(t.k, t.i)} : Finset (Sym2 (Fin n))), f e := fun f ↦ by
    rw [Fin.sum_univ_three, transianicTriangleEdge_zero, transianicTriangleEdge_one,
      transianicTriangleEdge_two, Finset.sum_insert h1,
      Finset.sum_pair (sym2_ne_of_ne_left t.hjk.ne t.hij.ne.symm), add_assoc]
  rw [hsum]
  have hd' := CrossRatioDiagram.disjoint_greenEdges_orangeEdges_of_isValid hd
  simp_rw [transianicEdgeIndex_apply, ← sub_ite_eq_of_disjoint hd', Finset.sum_sub_distrib,
    sum_boole_comm]

/-- Universal vanishing of the convergence index $\Delta_q^{\langle ijk \rangle} = 0$ for all
$n$, all ordered triples $t$, and all cross-ratio indices $q$ (`Arxiv_4.tex:1066-1072, 2127`). -/
theorem convergenceIndex_eq_zero (n : ℕ) (t : OrderedTriple n)
    (q : Fin (algCrossRatios n t).length) : convergenceIndex n t q = 0 := by
  let d := (algCrossRatios n t)[q]
  have hmem : d ∈ algCrossRatios n t := by
    simpa only [d, Fin.getElem_fin] using List.getElem_mem q.isLt
  have hd : d.IsValid := isValid_of_mem_algCrossRatios hmem
  rw [convergenceIndex_apply, show (∑ l ∈ Finset.univ \ t.toFinset,
    transianicVertexMatrix n t l q) =
      ((d.vertices \ t.toFinset).card : ℤ) from by
        simpa only [d, transianicVertexMatrix_apply] using sum_sdiff_vertexIndex_eq_card t d,
    show (∑ e : Fin 3, transianicTriangleMatrix n t e q) =
      ∑ e : Fin 3, transianicEdgeIndex d (transianicTriangleEdge t e) from by
        simp [d, transianicTriangleMatrix_apply], sum_edgeIndex_triangleEdges t hd]
  rw [algCrossRatios_def, List.mem_flatMap] at hmem
  rcases hmem with ⟨m, _, hm_mem⟩
  rw [algCrossRatiosFor_def] at hm_mem; split_ifs at hm_mem with hm
  · simp at hm_mem
  · obtain ⟨hv, hu_in, hv_in, hw_in, huv, huw, hvw⟩ := chamberTriple_spec'' t (chamberOf t m)
    set uvw := chamberTriple t (chamberOf t m)
    let E : Finset (Sym2 (Fin n)) := {s(t.i, t.j), s(t.j, t.k), s(t.k, t.i)}
    have hquad_single {u v w : Fin n} (hu : u ∈ t.toFinset) (hv' : v ∈ t.toFinset)
        (hw : w ∈ t.toFinset) (huv' : u ≠ v) (huw' : u ≠ w) :
        1 + ((∑ g ∈ (CrossRatioDiagram.quad u v w m).greenEdges, if g ∈ E then (1 : ℤ) else 0) -
          ∑ o ∈ (CrossRatioDiagram.quad u v w m).orangeEdges, if o ∈ E then 1 else 0) -
          ((CrossRatioDiagram.quad u v w m).vertices \ t.toFinset).card = 0 := by
      have hg1 : s(u, v) ∈ E := pair_mem_triangleEdges t hu hv' huv'
      have hg2 : s(w, m) ∉ E := pair_not_mem_triangleEdges t hm
      have ho1 : s(u, w) ∈ E := pair_mem_triangleEdges t hu hw huw'
      have ho2 : s(v, m) ∉ E := pair_not_mem_triangleEdges t hm
      have hgne : s(u, v) ≠ s(w, m) := fun h ↦ hg2 (h ▸ hg1)
      have hone : s(u, w) ≠ s(v, m) := fun h ↦ ho2 (h ▸ ho1)
      rw [CrossRatioDiagram.greenEdges_quad, CrossRatioDiagram.orangeEdges_quad,
        CrossRatioDiagram.vertices_quad, Finset.sum_pair hgne,
        Finset.sum_pair hone, ite_eq_left_iff.mpr fun h ↦ absurd hg1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hg2, ite_eq_left_iff.mpr fun h ↦ absurd ho1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h ho2, Finset.insert_sdiff_of_mem _ hu,
        Finset.insert_sdiff_of_mem _ hv', Finset.insert_sdiff_of_mem _ hw,
        Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_singleton_left.mpr hm),
        Finset.card_singleton]; norm_num
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and] at hm_mem
    rcases hm_mem with (hd_eq | hd_eq) | ⟨p, ⟨hpn, hpm⟩, hd_eq⟩
    · rw [hd_eq]; exact hquad_single hu_in hv_in hw_in huv huw
    · rw [hd_eq]; exact hquad_single hw_in hv_in hu_in hvw.symm huw.symm
    · have hdisj : Disjoint ({p, m} : Finset (Fin n)) t.toFinset := Finset.disjoint_left.mpr (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
      rw [← hd_eq]; split_ifs with hc
      · have hg1 : s(uvw.1, uvw.2.1) ∈ E := pair_mem_triangleEdges t hu_in hv_in huv
        have hg2 : s(uvw.2.1, uvw.2.2) ∈ E := pair_mem_triangleEdges t hv_in hw_in hvw
        have hg3 : s(p, m) ∉ E := pair_not_mem_triangleEdges t hm
        have ho1 : s(uvw.1, uvw.2.2) ∈ E := pair_mem_triangleEdges t hu_in hw_in huw
        have ho2 : s(uvw.2.1, p) ∉ E := pair_not_mem_triangleEdges t hpn
        have ho3 : s(uvw.2.1, m) ∉ E := pair_not_mem_triangleEdges t hm
        have hgn1 : s(uvw.1, uvw.2.1) ∉ ({s(uvw.2.1, uvw.2.2), s(p, m)} : Finset (Sym2 (Fin n))) :=
          by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
             · exact sym2_ne_of_ne_left huv huw h
             · exact hg3 (h ▸ hg1)
        have hon1 : s(uvw.1, uvw.2.2) ∉ ({s(uvw.2.1, p), s(uvw.2.1, m)} : Finset (Sym2 (Fin n))) :=
          by simp only [Finset.mem_insert, Finset.mem_singleton]
             rintro (h | h) <;> [exact ho2 (h ▸ ho1); exact ho3 (h ▸ ho1)]
        have hgn2 : s(uvw.2.1, uvw.2.2) ≠ s(p, m) := fun h ↦ hg3 (h ▸ hg2)
        rw [CrossRatioDiagram.greenEdges_cubic, CrossRatioDiagram.orangeEdges_cubic,
          CrossRatioDiagram.vertices_cubic, Finset.sum_insert hgn1,
          Finset.sum_pair hgn2, Finset.sum_insert hon1,
          Finset.sum_eq_zero (fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact ite_eq_right_iff.mpr fun h ↦ absurd h ‹_›),
          ite_eq_left_iff.mpr fun h ↦ absurd hg1 h, ite_eq_left_iff.mpr fun h ↦ absurd hg2 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hg3, ite_eq_left_iff.mpr fun h ↦ absurd ho1 h,
          Finset.insert_sdiff_of_mem _ hu_in, Finset.insert_sdiff_of_mem _ hv_in,
          Finset.insert_sdiff_of_mem _ hw_in, Finset.sdiff_eq_self_iff_disjoint.mpr hdisj,
          Finset.card_pair hpm.ne]; norm_num
      · let vp := vertexOfChamber t (chamberOf t p)
        have hvp_in : vp ∈ t.toFinset := vertexOfChamber_mem_toFinset t (chamberOf t p)
        have hvp_ne : vp ≠ uvw.2.1 := fun heq ↦ hc (vertexOfChamber_injective t (hv ▸ heq))
        have hg1 : s(vp, uvw.2.1) ∈ E := pair_mem_triangleEdges t hvp_in hv_in hvp_ne
        have hg2 : s(p, m) ∉ E := pair_not_mem_triangleEdges t hm
        have ho1 : s(vp, p) ∉ E := pair_not_mem_triangleEdges t hpn
        have ho2 : s(uvw.2.1, m) ∉ E := pair_not_mem_triangleEdges t hm
        have hgne : s(vp, uvw.2.1) ≠ s(p, m) := fun h ↦ hg2 (h ▸ hg1)
        rw [CrossRatioDiagram.greenEdges_quad, CrossRatioDiagram.orangeEdges_quad,
          CrossRatioDiagram.vertices_quad, Finset.sum_pair hgne,
          Finset.sum_eq_zero (fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact ite_eq_right_iff.mpr fun h ↦ absurd h ‹_›),
          ite_eq_left_iff.mpr fun h ↦ absurd hg1 h, ite_eq_right_iff.mpr fun h ↦ absurd h hg2,
          Finset.insert_sdiff_of_mem _ hvp_in, Finset.insert_sdiff_of_mem _ hv_in,
          Finset.sdiff_eq_self_iff_disjoint.mpr hdisj, Finset.card_pair hpm.ne]; norm_num

/-- Polygonal coefficient ratio $f_q(\mathbf{m})$ (`\eqref{coeff_ratios_1}`). -/
noncomputable def polygonalCoeffRatio (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (q : Fin (algCrossRatios n t).length) (m : Fin (algCrossRatios n t).length → ℕ) : ℝ :=
  polygonalCoeff D t a (m + Pi.single q 1) / (((m q : ℝ) + 1) * polygonalCoeff D t a m)

theorem polygonalCoeffRatio_def (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (q : Fin (algCrossRatios n t).length) : polygonalCoeffRatio D t a q = fun m ↦
    polygonalCoeff D t a (m + Pi.single q 1) / (((m q : ℝ) + 1) * polygonalCoeff D t a m) := by
  with_unfolding_all rfl
@[simp] theorem polygonalCoeffRatio_apply (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (q : Fin (algCrossRatios n t).length) (m : Fin (algCrossRatios n t).length → ℕ) :
    polygonalCoeffRatio D t a q m = polygonalCoeff D t a (m + Pi.single q 1) /
      (((m q : ℝ) + 1) * polygonalCoeff D t a m) := by with_unfolding_all rfl

/-- Horn asymptotic limit $F_q(\mathbf{m})$ (`\eqref{convegence_radius}`). -/
noncomputable def hornLimit {n : ℕ} (t : OrderedTriple n)
    (q : Fin (algCrossRatios n t).length) (m : Fin (algCrossRatios n t).length → ℕ) : ℝ :=
  (∏ l ∈ Finset.univ \ t.toFinset, (-1 : ℝ) ^ (transianicVertexMatrix n t l q) *
      ((polygonalVertexExp t l m : ℝ)) ^ (transianicVertexMatrix n t l q)) /
    ((m q : ℝ) * ∏ e : Fin 3, ((polygonalEdgeExp t e m : ℝ)) ^ (transianicTriangleMatrix n t e q))

theorem hornLimit_def {n : ℕ} (t : OrderedTriple n) (q : Fin (algCrossRatios n t).length) :
    hornLimit t q = fun m ↦ (∏ l ∈ Finset.univ \ t.toFinset, (-1 : ℝ) ^
        (transianicVertexMatrix n t l q) * ((polygonalVertexExp t l m : ℝ)) ^
          (transianicVertexMatrix n t l q)) /
      ((m q : ℝ) * ∏ e : Fin 3,
        ((polygonalEdgeExp t e m : ℝ)) ^ (transianicTriangleMatrix n t e q)) := by
  with_unfolding_all rfl
@[simp] theorem hornLimit_apply {n : ℕ} (t : OrderedTriple n)
    (q : Fin (algCrossRatios n t).length) (m : Fin (algCrossRatios n t).length → ℕ) :
    hornLimit t q m = (∏ l ∈ Finset.univ \ t.toFinset, (-1 : ℝ) ^ (transianicVertexMatrix n t l q) *
        ((polygonalVertexExp t l m : ℝ)) ^ (transianicVertexMatrix n t l q)) /
      ((m q : ℝ) * ∏ e : Fin 3,
        ((polygonalEdgeExp t e m : ℝ)) ^ (transianicTriangleMatrix n t e q)) := by
  with_unfolding_all rfl

/-- Horn convergence radius $r_q(\mathbf{m}) = |F_q(\mathbf{m})|^{-1}$
(`\eqref{coeff_ratios_2}`). -/
noncomputable def hornRadius {n : ℕ} (t : OrderedTriple n)
    (q : Fin (algCrossRatios n t).length) (m : Fin (algCrossRatios n t).length → ℕ) : ℝ :=
  |hornLimit t q m|⁻¹

theorem hornRadius_def {n : ℕ} (t : OrderedTriple n) (q : Fin (algCrossRatios n t).length) :
    hornRadius t q = fun m ↦ |hornLimit t q m|⁻¹ := by with_unfolding_all rfl
@[simp] theorem hornRadius_apply {n : ℕ} (t : OrderedTriple n)
    (q : Fin (algCrossRatios n t).length) (m : Fin (algCrossRatios n t).length → ℕ) :
    hornRadius t q m = |hornLimit t q m|⁻¹ := by with_unfolding_all rfl

/-- Step $+1$ identity $(c)_{k+1} = (c + k)(c)_k$ for `intPochhammer` away from integer poles. -/
theorem intPochhammer_add_one {c : ℝ} (hc : ∀ j : ℤ, c + (j : ℝ) ≠ 0) (k : ℤ) :
    intPochhammer c (k + 1) = (c + (k : ℝ)) * intPochhammer c k := by
  have h0 : ∀ m : ℕ, c ≠ -(m : ℝ) := fun m h ↦ hc (m : ℤ) (by push_cast; linarith)
  have hk : ∀ m : ℕ, c + (k : ℝ) ≠ -(m : ℝ) := fun m h ↦ hc (k + m) (by push_cast; linarith)
  have hk1 : ∀ m : ℕ, c + ((k + 1 : ℤ) : ℝ) ≠ -(m : ℝ) := fun m h ↦ by
    push_cast at h; exact hc (k + 1 + m) (by push_cast; linarith)
  rw [intPochhammer_eq_gamma_div k h0 hk, intPochhammer_eq_gamma_div (k + 1) h0 hk1,
    Int.cast_add, Int.cast_one, ← add_assoc, Real.Gamma_add_one (hc k)]; ring

/-- Step $-1$ identity $(c)_{k-1} = (c)_k / (c + k - 1)$ for `intPochhammer` away from poles. -/
theorem intPochhammer_sub_one {c : ℝ} (hc : ∀ j : ℤ, c + (j : ℝ) ≠ 0) (k : ℤ) :
    intPochhammer c (k - 1) = intPochhammer c k / (c + (k : ℝ) - 1) := by
  have h := intPochhammer_add_one hc (k - 1)
  rw [sub_add_cancel, Int.cast_sub, Int.cast_one, ← add_sub_assoc] at h
  rw [h, mul_div_cancel_left₀ _ (by simpa [← add_sub_assoc] using hc (k - 1))]

private theorem polygonalVertexExp_add_single {n : ℕ} (t : OrderedTriple n) (l : Fin n)
    (q : Fin (algCrossRatios n t).length) (m : Fin (algCrossRatios n t).length → ℕ) :
    polygonalVertexExp t l (m + Pi.single q 1) =
      polygonalVertexExp t l m + if l ∈ (algCrossRatios n t)[q].vertices then 1 else 0 := by
  let m' : Fin (algCrossRatios n t).length → ℕ := m + Pi.single q 1
  change polygonalVertexExp t l m' = _; rw [polygonalVertexExp_apply, polygonalVertexExp_apply]
  have hterm (p : Fin (algCrossRatios n t).length) :
      (if l ∈ (algCrossRatios n t)[p].vertices then m' p else 0) =
        (if l ∈ (algCrossRatios n t)[p].vertices then m p else 0) +
          (if p = q then (if l ∈ (algCrossRatios n t)[q].vertices then 1 else 0) else 0) := by
    simp only [m', Pi.add_apply, Pi.single_apply]; split_ifs <;> simp_all
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem polygonalEdgeExp_add_single {n : ℕ} (t : OrderedTriple n) (e : Fin 3)
    (q : Fin (algCrossRatios n t).length) (m : Fin (algCrossRatios n t).length → ℕ) :
    polygonalEdgeExp t e (m + Pi.single q 1) =
      polygonalEdgeExp t e m + transianicTriangleMatrix n t e q := by
  let m' : Fin (algCrossRatios n t).length → ℕ := m + Pi.single q 1
  change polygonalEdgeExp t e m' = _; rw [polygonalEdgeExp_apply, polygonalEdgeExp_apply]
  have hterm (p : Fin (algCrossRatios n t).length) :
      transianicTriangleMatrix n t e p * (m' p : ℤ) = transianicTriangleMatrix n t e p * (m p : ℤ) +
        (if p = q then transianicTriangleMatrix n t e q else 0) := by
    simp only [m', Pi.add_apply, Pi.single_apply]; split_ifs with hp
    · subst hp; push_cast; ring
    · push_cast; simp
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem polygonalVertexExp_smul_nat {n : ℕ} (t : OrderedTriple n) (l : Fin n) (k : ℕ)
    (m : Fin (algCrossRatios n t).length → ℕ) :
    polygonalVertexExp t l (fun p ↦ k * m p) = k * polygonalVertexExp t l m := by
  rw [polygonalVertexExp_apply, polygonalVertexExp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp

private theorem polygonalEdgeExp_smul_nat {n : ℕ} (t : OrderedTriple n) (e : Fin 3) (k : ℕ)
    (m : Fin (algCrossRatios n t).length → ℕ) :
    polygonalEdgeExp t e (fun p ↦ k * m p) = (k : ℤ) * polygonalEdgeExp t e m := by
  rw [polygonalEdgeExp_apply, polygonalEdgeExp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; push_cast; ring

private theorem transianicTriangleMatrix_cases {n : ℕ} (t : OrderedTriple n) (e : Fin 3)
    (q : Fin (algCrossRatios n t).length) : transianicTriangleMatrix n t e q = 1 ∨
      transianicTriangleMatrix n t e q = -1 ∨ transianicTriangleMatrix n t e q = 0 := by
  rw [transianicTriangleMatrix_apply, transianicEdgeIndex_apply]; split_ifs <;> simp

/-- Exact rational formula for `polygonalCoeffRatio D t a q m` (`\eqref{coeff_ratios_1}`–`3`). -/
theorem polygonalCoeffRatio_eq (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (q : Fin (algCrossRatios n t).length) (m : Fin (algCrossRatios n t).length → ℕ)
    (ha : ∀ l ∉ t.toFinset, ∀ j : ℕ, a l ≠ -(j : ℝ))
    (hden : ∀ e : Fin 3, ∀ j : ℤ, 1 + triangleEdgeDualSum D a t e + (j : ℝ) ≠ 0) :
    polygonalCoeffRatio D t a q m = (∏ l ∈ Finset.univ \ t.toFinset,
        (-1 : ℝ) ^ (transianicVertexMatrix n t l q) *
          (a l + (polygonalVertexExp t l m : ℝ)) ^ (transianicVertexMatrix n t l q)) /
      (((m q : ℝ) + 1) * ∏ e : Fin 3, (1 + triangleEdgeDualSum D a t e +
        (polygonalEdgeExp t e m : ℝ) - if transianicTriangleMatrix n t e q = -1 then 1 else 0) ^
          (transianicTriangleMatrix n t e q)) := by
  let S := Finset.univ \ t.toFinset; let m' : Fin (algCrossRatios n t).length → ℕ :=
    m + Pi.single q 1
  let numF (l : Fin n) (k : Fin (algCrossRatios n t).length → ℕ) : ℝ :=
    (-1 : ℝ) ^ polygonalVertexExp t l k * (ascPochhammer ℝ (polygonalVertexExp t l k)).eval (a l)
  let denF (e : Fin 3) (k : Fin (algCrossRatios n t).length → ℕ) : ℝ :=
    intPochhammer (1 + triangleEdgeDualSum D a t e) (polygonalEdgeExp t e k)
  have hcoeff (k) : polygonalCoeff D t a k = (∏ l ∈ S, numF l k) / ∏ e : Fin 3, denF e k := by
    rw [polygonalCoeff_apply, Fin.prod_univ_three]
    simp only [denF, triangleEdgeDualSum_zero, triangleEdgeDualSum_one, triangleEdgeDualSum_two,
      mul_assoc, S, numF]
  have hp0 {l : Fin n} (hl : l ∈ S) (k) :
      (ascPochhammer ℝ (polygonalVertexExp t l k)).eval (a l) ≠ 0 := by
    rw [← intPochhammer_natCast]
    exact intPochhammer_natCast_ne_zero (ha l (Finset.mem_sdiff.mp hl).2)
  have hnumF_ne {l : Fin n} (hl : l ∈ S) (k) : numF l k ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (hp0 hl k)
  have hdenF_ne (e : Fin 3) (k) : denF e k ≠ 0 :=
    intPochhammer_ne_zero (fun j h ↦ hden e (j : ℤ) (by push_cast; linarith))
      fun j h ↦ hden e (polygonalEdgeExp t e k + j) (by push_cast; linarith)
  have hnum_ratio {l : Fin n} (hl : l ∈ S) : numF l m' / numF l m =
      (-1 : ℝ) ^ (transianicVertexMatrix n t l q) *
        (a l + (polygonalVertexExp t l m : ℝ)) ^ (transianicVertexMatrix n t l q) := by
    have h0 := hnumF_ne hl m; dsimp only [numF,
      m'] at h0 ⊢; rw [polygonalVertexExp_add_single t l q m]
    by_cases hmem : l ∈ (algCrossRatios n t)[q].vertices
    · have hvm : transianicVertexMatrix n t l q = 1 := by
        simp only [transianicVertexMatrix_apply, Fin.getElem_fin, transianicVertexIndex_apply,
          ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not]; exact hmem
      simp only [Fin.getElem_fin] at hmem ⊢
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), hvm, pow_succ, ascPochhammer_succ_right,
        eval_mul, eval_add, eval_X, eval_natCast, zpow_one, zpow_one]
      have hpow_ne : (-1 : ℝ) ^ polygonalVertexExp t l m ≠ 0 := pow_ne_zero _ (by norm_num)
      have hpa := hp0 hl m
      rw [mul_assoc ((-1 : ℝ) ^ _), mul_div_mul_left _ _ hpow_ne, mul_left_comm (-1 : ℝ),
        mul_div_cancel_left₀ _ hpa]
    · have hvm : transianicVertexMatrix n t l q = 0 := by
        simp only [transianicVertexMatrix_apply, Fin.getElem_fin, transianicVertexIndex_apply,
          ite_eq_right_iff, one_ne_zero, imp_false]; exact hmem
      simp only [Fin.getElem_fin] at hmem ⊢
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), add_zero, hvm, zpow_zero, zpow_zero,
        mul_one, div_self h0]
  have hden_ratio (e : Fin 3) : denF e m' / denF e m =
      (1 + triangleEdgeDualSum D a t e + (polygonalEdgeExp t e m : ℝ) -
        if transianicTriangleMatrix n t e q = -1 then 1 else 0) ^
          (transianicTriangleMatrix n t e q) := by
    have hd_ne := hdenF_ne e m; dsimp only [denF,
      m'] at hd_ne ⊢; rw [polygonalEdgeExp_add_single t e q m]
    rcases transianicTriangleMatrix_cases t e q with hb | hb | hb
    · rw [hb, ite_eq_right_iff.mpr (by decide), sub_zero, zpow_one,
        intPochhammer_add_one (hden e), mul_div_cancel_right₀ _ hd_ne]
    · rw [hb, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zpow_neg, zpow_one, ← sub_eq_add_neg,
        intPochhammer_sub_one (hden e), div_div, mul_comm, ← div_div, div_self hd_ne, one_div]
    · rw [hb, ite_eq_right_iff.mpr (by decide), add_zero, zpow_zero, div_self hd_ne]
  have hS : (∏ l ∈ S, numF l m') / (∏ l ∈ S, numF l m) = ∏ l ∈ S, (-1 : ℝ) ^
      (transianicVertexMatrix n t l q) * (a l + (polygonalVertexExp t l m : ℝ)) ^
        (transianicVertexMatrix n t l q) := by
    rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun l hl ↦ hnum_ratio hl
  have hE : (∏ e : Fin 3, denF e m') / (∏ e : Fin 3, denF e m) = ∏ e : Fin 3,
      (1 + triangleEdgeDualSum D a t e + (polygonalEdgeExp t e m : ℝ) -
        if transianicTriangleMatrix n t e q = -1 then 1 else 0) ^
          (transianicTriangleMatrix n t e q) := by
    rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun e _ ↦ hden_ratio e
  rw [polygonalCoeffRatio_apply, hcoeff m', hcoeff m, ← hS, ← hE]
  field_simp [Finset.prod_ne_zero_iff.mpr fun l hl ↦ hnumF_ne hl m,
    Finset.prod_ne_zero_iff.mpr fun e _ ↦ hdenF_ne e m,
    Finset.prod_ne_zero_iff.mpr fun e _ ↦ hdenF_ne e m', (by positivity : (m q : ℝ) + 1 ≠ 0)]

/-- Horn limit theorem (`\eqref{coeff_ratios_2}`–`\eqref{convegence_radius}`). -/
theorem tendsto_polygonalCoeffRatio (D : ℝ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (q : Fin (algCrossRatios n t).length) (m : Fin (algCrossRatios n t).length → ℕ)
    (hmq : 0 < m q)
    (he : ∀ e : Fin 3, transianicTriangleMatrix n t e q ≠ 0 → polygonalEdgeExp t e m ≠ 0)
    (ha : ∀ l ∉ t.toFinset, ∀ j : ℕ, a l ≠ -(j : ℝ))
    (hden : ∀ e : Fin 3, ∀ j : ℤ, 1 + triangleEdgeDualSum D a t e + (j : ℝ) ≠ 0) :
    Tendsto (fun k : ℕ ↦ polygonalCoeffRatio D t a q (fun p ↦ k * m p)) atTop (𝓝 (hornLimit t q m))
      := by
  let S := Finset.univ \ t.toFinset; let v (l : Fin n) : ℤ := transianicVertexMatrix n t l q
  let b (e : Fin 3) : ℤ := transianicTriangleMatrix n t e q
  let shift (e : Fin 3) : ℝ := if b e = -1 then 1 else 0
  let c (e : Fin 3) : ℝ := 1 + triangleEdgeDualSum D a t e
  let g (k : ℕ) : ℝ := (∏ l ∈ S, (-1 : ℝ) ^ v l *
      ((polygonalVertexExp t l m : ℝ) + a l / (k : ℝ)) ^ v l) /
    (((m q : ℝ) + 1 / (k : ℝ)) *
      ∏ e : Fin 3, ((polygonalEdgeExp t e m : ℝ) + (c e - shift e) / (k : ℝ)) ^ b e)
  have hev : ∀ᶠ k : ℕ in atTop, polygonalCoeffRatio D t a q (fun p ↦ k * m p) = g k := by
    refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [polygonalCoeffRatio_eq D t a q (fun p ↦ k * m p) ha hden]
    have hnum_fac (l : Fin n) :
        (-1 : ℝ) ^ v l * (a l + (polygonalVertexExp t l (fun p ↦ k * m p) : ℝ)) ^ v l =
          (k : ℝ) ^ v l * ((-1 : ℝ) ^ v l * ((polygonalVertexExp t l m : ℝ) +
            a l / (k : ℝ)) ^ v l) := by
      rw [polygonalVertexExp_smul_nat, Nat.cast_mul,
        show a l + (k : ℝ) * (polygonalVertexExp t l m : ℝ) =
          (k : ℝ) * ((polygonalVertexExp t l m : ℝ) + a l / (k : ℝ)) by field_simp [hk0]; ring,
        mul_zpow]; ring
    have hden_fac (e : Fin 3) : (c e +
      (polygonalEdgeExp t e (fun p ↦ k * m p) : ℝ) - shift e) ^ b e =
        (k : ℝ) ^ b e * ((polygonalEdgeExp t e m : ℝ) + (c e - shift e) / (k : ℝ)) ^ b e := by
      rw [polygonalEdgeExp_smul_nat, Int.cast_mul, Int.cast_natCast,
        show c e + (k : ℝ) * (polygonalEdgeExp t e m : ℝ) - shift e =
          (k : ℝ) * ((polygonalEdgeExp t e m : ℝ) + (c e - shift e) / (k : ℝ)) by
            field_simp [hk0]; ring, mul_zpow]
    have hpow_sum : (∑ l ∈ S, v l) = 1 + ∑ e : Fin 3, b e := by
      have hci := convergenceIndex_eq_zero n t q; rw [convergenceIndex_apply] at hci; dsimp only [S,
        v, b]
      omega
    have hnum_prod : (∏ l ∈ S, (-1 : ℝ) ^ v l *
          (a l + (polygonalVertexExp t l (fun p ↦ k * m p) : ℝ)) ^ v l) = (k : ℝ) ^ (∑ l ∈ S, v l) *
        ∏ l ∈ S, (-1 : ℝ) ^ v l * ((polygonalVertexExp t l m : ℝ) + a l / (k : ℝ)) ^ v l := by
      rw [Finset.prod_congr rfl fun l _ ↦ hnum_fac l, Finset.prod_mul_distrib,
        prod_zpow_eq_zpow_sum S hk0 v]
    have hden_prod : (((k * m q : ℕ) : ℝ) + 1) * (∏ e : Fin 3, (c e +
          (polygonalEdgeExp t e (fun p ↦ k * m p) : ℝ) - shift e) ^ b e) =
        (k : ℝ) ^ (1 + ∑ e : Fin 3, b e) * (((m q : ℝ) + 1 / (k : ℝ)) *
          ∏ e : Fin 3, ((polygonalEdgeExp t e m : ℝ) + (c e - shift e) / (k : ℝ)) ^ b e) := by
      rw [show ((k * m q : ℕ) : ℝ) + 1 = (k : ℝ) ^ (1 : ℤ) * ((m q : ℝ) + 1 / (k : ℝ)) from by
          rw [Nat.cast_mul, zpow_one]; field_simp [hk0], Finset.prod_congr rfl fun e _ ↦ hden_fac e,
        Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum Finset.univ hk0 b, zpow_add₀ hk0]; ring
    rw [hnum_prod, hden_prod, hpow_sum]; exact mul_div_mul_left _ _ (zpow_ne_zero _ hk0)
  have hnum_lim : Tendsto (fun k : ℕ ↦ ∏ l ∈ S, (-1 : ℝ) ^ v l *
        ((polygonalVertexExp t l m : ℝ) + a l / (k : ℝ)) ^ v l)
      atTop (𝓝 (∏ l ∈ S, (-1 : ℝ) ^ v l * ((polygonalVertexExp t l m : ℝ)) ^ v l)) := by
    refine tendsto_finset_prod' S fun l _ ↦ tendsto_const_nhds.mul ?_
    have hv0 : 0 ≤ v l := by
      rw [show v l = transianicVertexMatrix n t l q from rfl, transianicVertexMatrix_apply,
        transianicVertexIndex_apply]; split_ifs <;> omega
    exact (by simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (a l)) :
      Tendsto (fun k : ℕ ↦ (polygonalVertexExp t l m : ℝ) + a l / (k : ℝ))
        atTop (𝓝 (polygonalVertexExp t l m : ℝ))).zpow₀ (v l) (Or.inr hv0)
  have hmq_lim : Tendsto (fun k : ℕ ↦ (m q : ℝ) + 1 / (k : ℝ)) atTop (𝓝 (m q : ℝ)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have he_lim : Tendsto (fun k : ℕ ↦
        ∏ e : Fin 3, ((polygonalEdgeExp t e m : ℝ) + (c e - shift e) / (k : ℝ)) ^ b e)
      atTop (𝓝 (∏ e : Fin 3, ((polygonalEdgeExp t e m : ℝ)) ^ b e)) := by
    refine tendsto_finset_prod' Finset.univ fun e _ ↦ ?_
    have hl : Tendsto (fun k : ℕ ↦ (polygonalEdgeExp t e m : ℝ) + (c e - shift e) / (k : ℝ))
        atTop (𝓝 (polygonalEdgeExp t e m : ℝ)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (c e - shift e))
    by_cases hbe : b e = 0 <;> [exact hl.zpow₀ (b e) (Or.inr (by rw [hbe]));
      exact hl.zpow₀ (b e) (Or.inl (Int.cast_ne_zero.mpr (he e hbe)))]
  have hden_lim_ne : (m q : ℝ) * ∏ e : Fin 3, ((polygonalEdgeExp t e m : ℝ)) ^ b e ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr hmq.ne') (Finset.prod_ne_zero_iff.mpr fun e _ ↦ ?_)
    by_cases hbe : b e = 0 <;> [simp [hbe]; exact zpow_ne_zero _ (Int.cast_ne_zero.mpr (he e hbe))]
  exact (hnum_lim.div (hmq_lim.mul he_lim) hden_lim_ne).congr'
    (Eventually.mono hev fun _ h ↦ h.symm)

/-- Nonvanishing of `hornLimit t q m` whenever `0 < m q` and `m` avoids zero edge exponents. -/
theorem hornLimit_ne_zero {n : ℕ} (t : OrderedTriple n) (q : Fin (algCrossRatios n t).length)
    (m : Fin (algCrossRatios n t).length → ℕ) (hmq : 0 < m q)
    (he : ∀ e : Fin 3, transianicTriangleMatrix n t e q ≠ 0 → polygonalEdgeExp t e m ≠ 0) :
    hornLimit t q m ≠ 0 := by
  rw [hornLimit_apply]
  refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦
      mul_ne_zero (zpow_ne_zero _ (by norm_num)) ?_)
    (mul_ne_zero (Nat.cast_ne_zero.mpr hmq.ne') (Finset.prod_ne_zero_iff.mpr fun e _ ↦ ?_))
  · by_cases hvl : transianicVertexMatrix n t l q = 0
    · rw [hvl, zpow_zero]; exact one_ne_zero
    · have hmem : l ∈ (algCrossRatios n t)[q].vertices := by
        by_contra hnot; apply hvl; rw [transianicVertexMatrix_apply, transianicVertexIndex_apply]
        simp only [Fin.getElem_fin] at hnot ⊢; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      have hle : m q ≤ polygonalVertexExp t l m := by
        rw [polygonalVertexExp_apply]
        have hq : m q = if l ∈ (algCrossRatios n t)[q].vertices then m q else 0 := by
          simp only [Fin.getElem_fin] at hmem ⊢
          exact (ite_eq_left_iff.mpr fun h ↦ absurd hmem h).symm
        refine hq.le.trans ?_
        convert Finset.single_le_sum (f := fun p : Fin (algCrossRatios n t).length ↦
          if l ∈ (algCrossRatios n t)[p].vertices then m p else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)
      exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.lt_of_lt_of_le hmq hle).ne')
  · by_cases hbe : transianicTriangleMatrix n t e q = 0
    · rw [hbe, zpow_zero]; exact one_ne_zero
    · exact zpow_ne_zero _ (Int.cast_ne_zero.mpr (he e hbe))

/-- Convergence of $|f_q(k\mathbf{m})|^{-1} \to r_q(\mathbf{m})$ (`\eqref{coeff_ratios_2}`). -/
theorem tendsto_inv_abs_polygonalCoeffRatio (D : ℝ) {n : ℕ} (t : OrderedTriple n)
    (a : Fin n → ℝ) (q : Fin (algCrossRatios n t).length)
    (m : Fin (algCrossRatios n t).length → ℕ) (hmq : 0 < m q)
    (he : ∀ e : Fin 3, transianicTriangleMatrix n t e q ≠ 0 → polygonalEdgeExp t e m ≠ 0)
    (ha : ∀ l ∉ t.toFinset, ∀ j : ℕ, a l ≠ -(j : ℝ))
    (hden : ∀ e : Fin 3, ∀ j : ℤ, 1 + triangleEdgeDualSum D a t e + (j : ℝ) ≠ 0) :
    Tendsto (fun k : ℕ ↦ |polygonalCoeffRatio D t a q (fun p ↦ k * m p)|⁻¹) atTop
      (𝓝 (hornRadius t q m)) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ |x|⁻¹) (hornLimit t q m) :=
    (continuousAt_inv₀ (abs_ne_zero.mpr (hornLimit_ne_zero t q m hmq he))).comp
      continuous_abs.continuousAt
  rw [hornRadius_apply]
  exact hcont.tendsto.comp (tendsto_polygonalCoeffRatio D t a q m hmq he ha hden)

end ConvergenceIndexAndHorn

/-! ### 4. Explicit Box, Pentagon, and Hexagon Convergence Domains (`Arxiv_4.tex:1229, 1616,
  2105`) -/

section ExplicitDomains

/-- Vanishing of both box convergence indices (`Arxiv_4.tex:1229`). -/
theorem convergenceIndex_box_123 (q : Fin (algCrossRatios 4 t_4_123).length) :
    convergenceIndex 4 t_4_123 q = 0 := convergenceIndex_eq_zero 4 t_4_123 q

private theorem sdiff_t_4_123 : Finset.univ \ t_4_123.toFinset = {3} := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, OrderedTriple.mem_toFinset,
    t_4_123_i, t_4_123_j, t_4_123_k, Finset.mem_singleton]; fin_cases x <;> decide

private theorem polygonalVertexExp_box_123 (m : Fin 2 → ℕ) :
    polygonalVertexExp t_4_123 3 (m ∘ (boxCrossIndex t_4_123).symm) = m 0 + m 1 := by
  rw [polygonalVertexExp_apply, ← Fintype.sum_equiv (boxCrossIndex t_4_123)
    (fun p : Fin 2 ↦ if (3 : Fin 4) ∈ (algCrossRatios 4 t_4_123)[boxCrossIndex t_4_123 p].vertices
      then (m ∘ (boxCrossIndex t_4_123).symm) (boxCrossIndex t_4_123 p) else 0) _ (fun _ ↦ rfl),
    Fin.sum_univ_two]; simp [algCrossRatios_box_123]

private theorem polygonalEdgeExp_box_123 (m : Fin 2 → ℕ) :
    polygonalEdgeExp t_4_123 0 (m ∘ (boxCrossIndex t_4_123).symm) = (m 0 : ℤ) ∧
      polygonalEdgeExp t_4_123 1 (m ∘ (boxCrossIndex t_4_123).symm) = (m 1 : ℤ) ∧
      polygonalEdgeExp t_4_123 2 (m ∘ (boxCrossIndex t_4_123).symm) = -((m 0 : ℤ) + m 1) := by
  have he (e : Fin 3) : polygonalEdgeExp t_4_123 e (m ∘ (boxCrossIndex t_4_123).symm) =
      ∑ p : Fin 2, transianicTriangleMatrix 4 t_4_123 e (boxCrossIndex t_4_123 p) * (m p : ℤ) := by
    rw [polygonalEdgeExp_apply]
    exact (Fintype.sum_equiv (boxCrossIndex t_4_123) _ _ fun _ ↦ by simp).symm
  refine ⟨?_, ?_, ?_⟩ <;> rw [he, Fin.sum_univ_two, transianicTriangleMatrix_box_123,
    transianicTriangleMatrix_box_123] <;> simp; ring

private theorem hornLimit_box_123_aux (m : Fin 2 → ℕ) (i : Fin 2) (hmi : 0 < m i) :
    hornLimit t_4_123 (boxCrossIndex t_4_123 i) (m ∘ (boxCrossIndex t_4_123).symm) =
      (((m 0 : ℝ) + m 1) / m i) ^ 2 := by
  obtain ⟨he0, he1, he2⟩ := polygonalEdgeExp_box_123 m
  rw [hornLimit_apply, sdiff_t_4_123, Finset.prod_singleton, transianicVertexMatrix_box_123,
    polygonalVertexExp_box_123, Fin.prod_univ_three, transianicTriangleMatrix_box_123,
    transianicTriangleMatrix_box_123, transianicTriangleMatrix_box_123, he0, he1, he2]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    · have hsum' : (m 0 : ℝ) + m 1 ≠ 0 := by positivity
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero, Equiv.symm_apply_apply,
        Function.comp_apply, zpow_one, zpow_zero, mul_one, one_mul, zpow_neg, Nat.cast_add,
        Int.cast_neg, Int.cast_add, Int.cast_natCast]
      field_simp [Nat.cast_ne_zero.mpr hmi.ne', hsum']

/-- Explicit first box Horn limit $F_1(m_1, m_2) = (m_1 + m_2)^2 / m_1^2$ (`Arxiv_4.tex:1231`). -/
theorem hornLimit_box_123_zero (m : Fin 2 → ℕ) (hm0 : 0 < m 0) :
    hornLimit t_4_123 (boxCrossIndex t_4_123 0) (m ∘ (boxCrossIndex t_4_123).symm) =
      (((m 0 : ℝ) + m 1) / m 0) ^ 2 := hornLimit_box_123_aux m 0 hm0

/-- Explicit second box Horn limit $F_2(m_1, m_2) = (m_1 + m_2)^2 / m_2^2$ (`Arxiv_4.tex:1233`). -/
theorem hornLimit_box_123_one (m : Fin 2 → ℕ) (hm1 : 0 < m 1) :
    hornLimit t_4_123 (boxCrossIndex t_4_123 1) (m ∘ (boxCrossIndex t_4_123).symm) =
      (((m 0 : ℝ) + m 1) / m 1) ^ 2 := hornLimit_box_123_aux m 1 hm1

/-- Explicit first box convergence radius $r_1 = m_1^2 / (m_1 + m_2)^2$ (`Arxiv_4.tex:1231`). -/
theorem hornRadius_box_123_zero (m : Fin 2 → ℕ) (hm0 : 0 < m 0) :
    hornRadius t_4_123 (boxCrossIndex t_4_123 0) (m ∘ (boxCrossIndex t_4_123).symm) =
      (m 0 : ℝ) ^ 2 / ((m 0 : ℝ) + m 1) ^ 2 := by
  rw [hornRadius_apply, hornLimit_box_123_zero m hm0, abs_of_nonneg (sq_nonneg _), div_pow, inv_div]

/-- Explicit second box convergence radius $r_2 = m_2^2 / (m_1 + m_2)^2$ (`Arxiv_4.tex:1233`). -/
theorem hornRadius_box_123_one (m : Fin 2 → ℕ) (hm1 : 0 < m 1) :
    hornRadius t_4_123 (boxCrossIndex t_4_123 1) (m ∘ (boxCrossIndex t_4_123).symm) =
      (m 1 : ℝ) ^ 2 / ((m 0 : ℝ) + m 1) ^ 2 := by
  rw [hornRadius_apply, hornLimit_box_123_one m hm1, abs_of_nonneg (sq_nonneg _), div_pow, inv_div]

/-- Curve identity $\sqrt{r_1} + \sqrt{r_2} = 1$ (`\eqref{convergence_F4}`, `Arxiv_4.tex:1235`). -/
theorem sqrt_hornRadius_box_123_add (m : Fin 2 → ℕ) (hm0 : 0 < m 0) (hm1 : 0 < m 1) :
    Real.sqrt (hornRadius t_4_123 (boxCrossIndex t_4_123 0) (m ∘ (boxCrossIndex t_4_123).symm)) +
      Real.sqrt (hornRadius t_4_123 (boxCrossIndex t_4_123 1) (m ∘ (boxCrossIndex t_4_123).symm)) =
        1 := by
  rw [hornRadius_box_123_zero m hm0, hornRadius_box_123_one m hm1, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
    Real.sqrt_sq (by positivity)]
  have hsum : (m 0 : ℝ) + m 1 ≠ 0 := by positivity
  field_simp [hsum]

private def boxPairEquiv : (Fin (algCrossRatios 4 t_4_123).length → ℕ) ≃ ℕ × ℕ where
  toFun k := (k (boxCrossIndex t_4_123 0), k (boxCrossIndex t_4_123 1))
  invFun mn q := if (boxCrossIndex t_4_123).symm q = 0 then mn.1 else mn.2
  left_inv k := funext fun q ↦ by
    dsimp only; generalize hq : (boxCrossIndex t_4_123).symm q = i
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      rw [← (Equiv.symm_apply_eq _).mp hq] <;> simp
  right_inv _ := by ext <;> simp

/-- Exact divergence outside the closed Horn domain for unit-weight ($a_i = 1, D = 4$) `t_4_123`. -/
theorem not_summable_polygonalTerm_box_123_ones (y : Fin (algCrossRatios 4 t_4_123).length → ℝ)
    (hy0 : 0 ≤ y (boxCrossIndex t_4_123 0)) (hy1 : 0 ≤ y (boxCrossIndex t_4_123 1))
    (hgt : 1 < Real.sqrt (y (boxCrossIndex t_4_123 0)) + Real.sqrt (y (boxCrossIndex t_4_123 1))) :
    ¬ Summable (polygonalTerm 4 t_4_123 (fun _ ↦ 1) y) := by
  intro hsum
  have hterm (mn : ℕ × ℕ) : polygonalTerm 4 t_4_123 (fun _ ↦ 1) y (boxPairEquiv.symm mn) =
      SpecialFunctions.appellF4Term 1 1 1 1 (y (boxCrossIndex t_4_123 0))
        (y (boxCrossIndex t_4_123 1)) mn := by
    let m : Fin 2 → ℕ := ![mn.1, mn.2]
    have hkeq : boxPairEquiv.symm mn = m ∘ (boxCrossIndex t_4_123).symm := by
      funext q; change (if (boxCrossIndex t_4_123).symm q = (0 : Fin 2) then mn.1 else mn.2) =
        m ((boxCrossIndex t_4_123).symm q)
      generalize hi : (boxCrossIndex t_4_123).symm q = i
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;> simp [m]
    rw [hkeq]; obtain ⟨he0, he1, he2⟩ := polygonalEdgeExp_box_123 m
    have hd01 : cycIntervalDualSum (4 : ℝ) (fun _ : Fin 4 ↦ 1) 0 1 = 0 := by
      rw [cycIntervalDualSum_apply, cycIntervalSum_of_le _ (by decide : (0 : Fin 4) ≤ 1),
        show Finset.Icc (0 : Fin 4) 1 = {0, 1} by decide, Finset.sum_pair (by decide)]; norm_num
    have hd12 : cycIntervalDualSum (4 : ℝ) (fun _ : Fin 4 ↦ 1) 1 2 = 0 := by
      rw [cycIntervalDualSum_apply, cycIntervalSum_of_le _ (by decide : (1 : Fin 4) ≤ 2),
        show Finset.Icc (1 : Fin 4) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]; norm_num
    have hd20 : cycIntervalDualSum (4 : ℝ) (fun _ : Fin 4 ↦ 1) 2 0 = -1 := by
      rw [cycIntervalDualSum_apply, cycIntervalSum_of_lt _ (by decide : (0 : Fin 4) < 2),
        show Finset.Ici (2 : Fin 4) = {2, 3} by decide, show Finset.Iic (0 : Fin 4) = {0} by decide,
        Finset.sum_pair (by decide), Finset.sum_singleton]; norm_num
    have hpow : (∏ p : Fin (algCrossRatios 4 t_4_123).length, y p ^
        (m ∘ (boxCrossIndex t_4_123).symm) p / ((m ∘ (boxCrossIndex t_4_123).symm) p).factorial) =
        (y (boxCrossIndex t_4_123 0) ^ mn.1 / (mn.1.factorial : ℝ)) *
          (y (boxCrossIndex t_4_123 1) ^ mn.2 / (mn.2.factorial : ℝ)) := by
      rw [← Fintype.prod_equiv (boxCrossIndex t_4_123)
        (fun p : Fin 2 ↦ y (boxCrossIndex t_4_123 p) ^ m p / (m p).factorial) _
        (fun _ ↦ by simp), Fin.prod_univ_two]; simp [m]
    have hrefl : intPochhammer (1 + (-1 : ℝ)) (-((mn.1 : ℤ) + mn.2)) =
        (-1 : ℝ) ^ (mn.1 + mn.2) / (ascPochhammer ℝ (mn.1 + mn.2)).eval 1 := by
      simpa only [add_neg_cancel, ← Nat.cast_add, sub_self] using
        intPochhammer_one_sub_neg_natCast 1 (mn.1 + mn.2)
    rw [polygonalTerm_apply, polygonalCoeff_apply, sdiff_t_4_123, Finset.prod_singleton,
      t_4_123_i, t_4_123_j, t_4_123_k, polygonalVertexExp_box_123, hd01, hd12, hd20, he0, he1, he2,
      show m 0 + m 1 = mn.1 + mn.2 from rfl, add_zero, show (m 0 : ℤ) = (mn.1 : ℤ) from rfl,
      show (m 1 : ℤ) = (mn.2 : ℤ) from rfl, intPochhammer_natCast, intPochhammer_natCast,
      show -((mn.1 : ℤ) + mn.2) = -((mn.1 : ℤ) + mn.2) from rfl, hrefl, hpow,
      SpecialFunctions.appellF4Term_mk]
    have hpoch (k : ℕ) : (ascPochhammer ℝ k).eval 1 ≠ 0 := by
      rw [← intPochhammer_natCast]; exact intPochhammer_natCast_ne_zero fun j ↦ by linarith
    field_simp [pow_ne_zero (mn.1 + mn.2) (by norm_num : (-1 : ℝ) ≠ 0),
      hpoch (mn.1 + mn.2), hpoch mn.1, hpoch mn.2]
  exact SpecialFunctions.not_summable_appellF4Term_ones_of_one_lt hy0 hy1 hgt
    (((boxPairEquiv.symm.summable_iff).mpr hsum).congr hterm)

/-- Exact Appell $F_4$ Horn convergence boundary `\eqref{convergence_F4}` for `t_4_123`. -/
theorem box_123_appellF4_convergence_boundary :
    (∀ (D : ℝ) (a : Fin 4 → ℝ) (y : Fin (algCrossRatios 4 t_4_123).length → ℝ),
      (∀ k : ℕ, 1 + cycIntervalDualSum D a 0 1 ≠ -(k : ℝ)) →
      (∀ k : ℕ, 1 + cycIntervalDualSum D a 1 2 ≠ -(k : ℝ)) →
      Real.sqrt |y (boxCrossIndex t_4_123 0)| + Real.sqrt |y (boxCrossIndex t_4_123 1)| < 1 →
      Summable (polygonalTerm D t_4_123 a y)) ∧
    (∀ y : Fin (algCrossRatios 4 t_4_123).length → ℝ, 0 ≤ y (boxCrossIndex t_4_123 0) →
      0 ≤ y (boxCrossIndex t_4_123 1) →
      1 < Real.sqrt (y (boxCrossIndex t_4_123 0)) + Real.sqrt (y (boxCrossIndex t_4_123 1)) →
      ¬ Summable (polygonalTerm 4 t_4_123 (fun _ ↦ 1) y)) :=
  ⟨fun D a y hc1 hc2 hy ↦ summable_polygonalTerm_box_123 D a y hc1 hc2 hy,
   fun y hy0 hy1 hgt ↦ not_summable_polygonalTerm_box_123_ones y hy0 hy1 hgt⟩

/-- Vanishing convergence index for pentagon master triple `t_5_123` (`Arxiv_4.tex:1616`). -/
theorem convergenceIndex_pentagon_123 (q : Fin (algCrossRatios 5 t_5_123).length) :
    convergenceIndex 5 t_5_123 q = 0 := convergenceIndex_eq_zero 5 t_5_123 q
/-- Vanishing convergence index for pentagon master triple `t_5_124` (`Arxiv_4.tex:1616`). -/
theorem convergenceIndex_pentagon_124 (q : Fin (algCrossRatios 5 t_5_124).length) :
    convergenceIndex 5 t_5_124 q = 0 := convergenceIndex_eq_zero 5 t_5_124 q
/-- Vanishing convergence index for hexagon master triple `t_6_123` (`Arxiv_4.tex:2105`). -/
theorem convergenceIndex_hexagon_123 (q : Fin (algCrossRatios 6 t_6_123).length) :
    convergenceIndex 6 t_6_123 q = 0 := convergenceIndex_eq_zero 6 t_6_123 q
/-- Vanishing convergence index for hexagon master triple `t_6_124` (`Arxiv_4.tex:2105`). -/
theorem convergenceIndex_hexagon_124 (q : Fin (algCrossRatios 6 t_6_124).length) :
    convergenceIndex 6 t_6_124 q = 0 := convergenceIndex_eq_zero 6 t_6_124 q
/-- Vanishing convergence index for hexagon master triple `t_6_125` (`Arxiv_4.tex:2105`). -/
theorem convergenceIndex_hexagon_125 (q : Fin (algCrossRatios 6 t_6_125).length) :
    convergenceIndex 6 t_6_125 q = 0 := convergenceIndex_eq_zero 6 t_6_125 q
/-- Vanishing convergence index for hexagon master triple `t_6_135` (`Arxiv_4.tex:2105`). -/
theorem convergenceIndex_hexagon_135 (q : Fin (algCrossRatios 6 t_6_135).length) :
    convergenceIndex 6 t_6_135 q = 0 := convergenceIndex_eq_zero 6 t_6_135 q

end ExplicitDomains

end Papers.arxiv_2507_01904
