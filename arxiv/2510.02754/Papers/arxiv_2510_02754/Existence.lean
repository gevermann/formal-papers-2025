module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun
   Ruan, "Box dimension of the graphs of recurrent fractal interpolation functions",
   arXiv:2510.02754, https://arxiv.org/abs/2510.02754. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2510_02754.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.Compact

/-!
# Existence and Uniqueness of Recurrent Fractal Interpolation Functions

Banach fixed-point construction of the unique recurrent fractal interpolation function (RFIF)
associated with `RFIFData` on $[x_0, x_N]$, together with the functional equation
$f(L_n(x)) = S_n(x) f(x) + q_n(x)$ for generalized affine RFIFs and a smart constructor from affine
data $(a_n, b_n, S_n, q_n)$.

## Main declarations

- `Papers.arxiv_2510_02754.RFIFData.domainMapInv`
- `Papers.arxiv_2510_02754.RFIFData.rfifFun`,
  `Papers.arxiv_2510_02754.RFIFData.rfifFun_of_notMem`,
  `Papers.arxiv_2510_02754.RFIFData.continuousOn_rfifFun`,
  `Papers.arxiv_2510_02754.RFIFData.rfifFun_x`,
  `Papers.arxiv_2510_02754.RFIFData.graph_subinterval_rfifFun`,
  `Papers.arxiv_2510_02754.RFIFData.existsUnique_rfif`
- `Papers.arxiv_2510_02754.GenAffineRFIF.rfifFun_domainMap_eq`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.domainMapInv_eq`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.mkOfAffine`

## Source correspondence

- `RFIF-JLLR-1002.tex`:
  - Section 1 (`L288-L293`):
    `RFIFData.existsUnique_rfif`, `RFIFData.rfifFun`, `RFIFData.graph_subinterval_rfifFun`
  - Section 4.2 (`L1055-L1057`):
    `GenAffineRFIF.rfifFun_domainMap_eq`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_02754

open Set
open scoped NNReal

section DomainMapInverse

namespace RFIFData

/-- The inverse map $L_n^{-1} : I_n \to D_n$ of the contractive homeomorphism $L_n$. -/
noncomputable def domainMapInv (d : RFIFData) (n : Fin d.N) (x : ℝ) : ℝ :=
  Function.invFunOn (d.L n) (d.domainInterval n) x

/-- Definitional unfolding of `RFIFData.domainMapInv`. -/
lemma domainMapInv_def (d : RFIFData) (n : Fin d.N) (x : ℝ) :
    d.domainMapInv n x = Function.invFunOn (d.L n) (d.domainInterval n) x := by
  rfl

/-- `d.domainMapInv n` maps `d.subinterval n` into `d.domainInterval n`. -/
theorem domainMapInv_mem_domainInterval (d : RFIFData) (n : Fin d.N) {x : ℝ}
    (hx : x ∈ d.subinterval n) : d.domainMapInv n x ∈ d.domainInterval n := by
  obtain ⟨u, hu, rfl⟩ := (d.hL_bij n).surjOn hx
  exact Function.invFunOn_mem ⟨u, hu, rfl⟩

/-- Right-inverse property $L_n(L_n^{-1}(x)) = x$ on $I_n$. -/
@[simp]
theorem domainMap_domainMapInv (d : RFIFData) (n : Fin d.N) {x : ℝ}
    (hx : x ∈ d.subinterval n) : d.L n (d.domainMapInv n x) = x := by
  obtain ⟨u, hu, rfl⟩ := (d.hL_bij n).surjOn hx
  exact Function.invFunOn_eq ⟨u, hu, rfl⟩

/-- Left-inverse property $L_n^{-1}(L_n(u)) = u$ on $D_n$. -/
@[simp]
theorem domainMapInv_domainMap (d : RFIFData) (n : Fin d.N) {u : ℝ}
    (hu : u ∈ d.domainInterval n) : d.domainMapInv n (d.L n u) = u := by
  have him : d.L n u ∈ d.subinterval n := (d.hL_bij n).mapsTo hu
  exact (d.hL_bij n).injOn (d.domainMapInv_mem_domainInterval n him) hu
    (d.domainMap_domainMapInv n him)

/-- Bijectivity of `d.domainMapInv n` from $I_n$ onto $D_n$. -/
theorem bijOn_domainMapInv (d : RFIFData) (n : Fin d.N) :
    BijOn (d.domainMapInv n) (d.subinterval n) (d.domainInterval n) := by
  refine InvOn.bijOn ?_ (fun _ hx ↦ d.domainMapInv_mem_domainInterval n hx) (d.hL_bij n).mapsTo
  exact ⟨fun _ hx ↦ d.domainMap_domainMapInv n hx, fun _ hu ↦ d.domainMapInv_domainMap n hu⟩

/-- Continuity of $L_n^{-1}$ on the compact subinterval $I_n$. -/
theorem continuousOn_domainMapInv (d : RFIFData) (n : Fin d.N) :
    ContinuousOn (d.domainMapInv n) (d.subinterval n) := by
  let _ : CompactSpace (d.domainInterval n) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : d.domainInterval n ≃ d.subinterval n := (d.hL_bij n).equiv (d.L n)
  have he_cont : Continuous e := by
    rw [continuous_iff_continuousAt]
    intro u
    have hcont : Continuous fun x : d.domainInterval n ↦ d.L n x.1 :=
      continuousOn_iff_continuous_domRestrict.mp (d.hL_cont n)
    exact Continuous.continuousAt (hcont.subtype_mk _)
  have hsymm : Continuous e.symm := he_cont.continuous_symm_of_equiv_compact_to_t2
  have hcont_sub : Continuous fun x : d.subinterval n ↦ d.domainMapInv n x.1 := by
    have h_eq : (fun x : d.subinterval n ↦ d.domainMapInv n x.1) = fun x ↦ (e.symm x).1 := by
      ext x
      have hx_eq : d.L n (e.symm x).1 = x.1 :=
        congrArg Subtype.val (e.apply_symm_apply x)
      exact (d.hL_bij n).injOn (d.domainMapInv_mem_domainInterval n x.2) (e.symm x).2
        ((d.domainMap_domainMapInv n x.2).trans hx_eq.symm)
    rw [h_eq]
    exact continuous_subtype_val.comp hsymm
  exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub

/-- Two distinct subintervals $I_n, I_m$ intersect at most at a partition node $x_k$. -/
private lemma subinterval_inter_eq_node (d : RFIFData) {n m : Fin d.N} (hne : n ≠ m) {x : ℝ}
    (hn : x ∈ d.subinterval n) (hm : x ∈ d.subinterval m) :
    ∃ k : Fin (d.N + 1), x = d.x k := by
  rw [mem_subinterval_iff] at hn hm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : n.succ ≤ m.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    have hx_eq : x = d.x n.succ := le_antisymm hn.2 ((d.hx.monotone hle).trans hm.1)
    exact ⟨n.succ, hx_eq⟩
  · have hle : m.succ ≤ n.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    have hx_eq : x = d.x m.succ := le_antisymm hm.2 ((d.hx.monotone hle).trans hn.1)
    exact ⟨m.succ, hx_eq⟩

/-- Evaluation of $F_n(L_n^{-1}(x_k), g(L_n^{-1}(x_k)))$ at any partition node $x_k \in I_n$
equals $y_k$ whenever $g$ interpolates $(x_j, y_j)$. -/
private lemma F_domainMapInv_node_eq (d : RFIFData) (n : Fin d.N) {g : ℝ → ℝ}
    (hg : ∀ j : Fin (d.N + 1), g (d.x j) = d.y j) {k : Fin (d.N + 1)}
    (hk : d.x k ∈ d.subinterval n) :
    d.F n (d.domainMapInv n (d.x k)) (g (d.domainMapInv n (d.x k))) = d.y k := by
  rw [mem_subinterval_iff] at hk
  have hk_cases : k = n.castSucc ∨ k = n.succ := by
    have h1 : n.1 ≤ k.1 := Fin.val_castSucc n ▸ d.hx.le_iff_le.mp hk.1
    have h2 : k.1 ≤ n.1 + 1 := Fin.val_succ n ▸ d.hx.le_iff_le.mp hk.2
    rcases Nat.eq_or_lt_of_le h1 with heq | hlt
    · exact Or.inl (Fin.ext (by rw [Fin.val_castSucc]; exact heq.symm))
    · exact Or.inr (Fin.ext (by rw [Fin.val_succ]; omega))
  have hrhs : (d.x k, d.y k) ∈
      ({(d.x n.castSucc, d.y n.castSucc), (d.x n.succ, d.y n.succ)} : Set (ℝ × ℝ)) := by
    rcases hk_cases with rfl | rfl <;> simp
  rw [← d.hW_interp n] at hrhs
  rcases hrhs with ⟨p, hp_mem, hp_eq⟩
  have hp_in_D : p.1 ∈ d.domainInterval n := by
    rcases hp_mem with rfl | rfl
    · exact left_mem_Icc.mpr (d.x_l_lt_r n).le
    · exact right_mem_Icc.mpr (d.x_l_lt_r n).le
  have hp_y : g p.1 = p.2 := by
    rcases hp_mem with rfl | rfl
    · exact hg (d.l n)
    · exact hg (d.r n)
  have hL_eq : d.L n p.1 = d.x k := congrArg Prod.fst hp_eq
  have hF_eq : d.F n p.1 p.2 = d.y k := congrArg Prod.snd hp_eq
  have hinv_eq : d.domainMapInv n (d.x k) = p.1 := by
    rw [← hL_eq, d.domainMapInv_domainMap n hp_in_D]
  rw [hinv_eq, hp_y, hF_eq]

end RFIFData

end DomainMapInverse

section ExistenceAndUniqueness

open BoundedContinuousFunction

/-- Closed affine space of continuous functions on $I = [x_0, x_N]$ interpolating $(x_k, y_k)$. -/
private def InterpSpace (d : RFIFData) : Set (d.totalInterval →ᵇ ℝ) :=
  {g : d.totalInterval →ᵇ ℝ | ∀ k : Fin (d.N + 1),
    g ⟨d.x k, (d.hx.monotone (Fin.zero_le _)), (d.hx.monotone (Fin.le_last _))⟩ = d.y k}

private lemma mem_totalInterval_x (d : RFIFData) (k : Fin (d.N + 1)) :
    d.x k ∈ d.totalInterval :=
  ⟨d.hx.monotone (Fin.zero_le _), d.hx.monotone (Fin.le_last _)⟩

private lemma isClosed_interpSpace (d : RFIFData) : IsClosed (InterpSpace d) := by
  have h_eq : InterpSpace d =
      ⋂ k : Fin (d.N + 1),
        {g : d.totalInterval →ᵇ ℝ | g ⟨d.x k, mem_totalInterval_x d k⟩ = d.y k} := by
    ext g; simp [InterpSpace]
  rw [h_eq]
  exact isClosed_iInter fun k ↦
    isClosed_eq (continuous_eval_const (⟨d.x k, mem_totalInterval_x d k⟩ : d.totalInterval))
      continuous_const

private noncomputable instance instCompleteSpaceInterpSpace (d : RFIFData) :
    CompleteSpace (InterpSpace d) :=
  (isClosed_interpSpace d).completeSpace_coe

/-- Extend $g \in \mathrm{InterpSpace}(d)$ from $[x_0, x_N]$ to $\mathbb{R}$ (bounded by $0$ off
$[x_0, x_N]$, since we only evaluate it inside $[x_0, x_N]$). -/
private noncomputable def extendInterp (d : RFIFData) (g : InterpSpace d) (x : ℝ) : ℝ := by
  classical exact if hx : x ∈ d.totalInterval then g.1 ⟨x, hx⟩ else 0

private lemma extendInterp_of_mem {d : RFIFData} (g : InterpSpace d) {x : ℝ}
    (hx : x ∈ d.totalInterval) : extendInterp d g x = g.1 ⟨x, hx⟩ := by
  classical simp [extendInterp, hx]

private lemma extendInterp_of_notMem {d : RFIFData} (g : InterpSpace d) {x : ℝ}
    (hx : x ∉ d.totalInterval) : extendInterp d g x = 0 := by
  classical simp [extendInterp, hx]

private lemma extendInterp_x {d : RFIFData} (g : InterpSpace d) (k : Fin (d.N + 1)) :
    extendInterp d g (d.x k) = d.y k := by
  rw [extendInterp_of_mem g (mem_totalInterval_x d k)]
  exact g.2 k

private lemma continuousOn_extendInterp {d : RFIFData} (g : InterpSpace d) :
    ContinuousOn (extendInterp d g) d.totalInterval := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h_eq : d.totalInterval.domRestrict (extendInterp d g) = fun x : d.totalInterval ↦ g.1 x :=
    funext fun x ↦ extendInterp_of_mem g x.2
  rw [h_eq]
  exact g.1.continuous

private lemma nonempty_interpSpace (d : RFIFData) : Nonempty (InterpSpace d) := by
  let _ : CompactSpace d.totalInterval := isCompact_iff_compactSpace.mp isCompact_Icc
  let seg : Fin d.N → ℝ → ℝ := fun n u ↦
    d.y n.castSucc +
      (d.y n.succ - d.y n.castSucc) * ((u - d.x n.castSucc) / (d.x n.succ - d.x n.castSucc))
  have hseg_left (n : Fin d.N) : seg n (d.x n.castSucc) = d.y n.castSucc := by
    simp [seg]
  have hseg_right (n : Fin d.N) : seg n (d.x n.succ) = d.y n.succ := by
    have hne : d.x n.succ - d.x n.castSucc ≠ 0 := (sub_pos.mpr (d.x_castSucc_lt_succ n)).ne'
    simp [seg, div_self hne]
  have hseg_node (n : Fin d.N) {k : Fin (d.N + 1)} (hk : d.x k ∈ d.subinterval n) :
      seg n (d.x k) = d.y k := by
    rw [RFIFData.mem_subinterval_iff] at hk
    have h1 : n.1 ≤ k.1 := Fin.val_castSucc n ▸ d.hx.le_iff_le.mp hk.1
    have h2 : k.1 ≤ n.1 + 1 := Fin.val_succ n ▸ d.hx.le_iff_le.mp hk.2
    rcases Nat.eq_or_lt_of_le h1 with hnk | hlt
    · have heq : k = n.castSucc := Fin.ext (by rw [Fin.val_castSucc]; exact hnk.symm)
      rw [heq, hseg_left]
    · have heq : k = n.succ := Fin.ext (by rw [Fin.val_succ]; omega)
      rw [heq, hseg_right]
  let f₀ : ℝ → ℝ := Set.piecewiseCover d.subinterval seg 0
  have hover : ∀ ⦃n m : Fin d.N⦄ ⦃x : ℝ⦄,
      x ∈ d.subinterval n → x ∈ d.subinterval m → seg n x = seg m x := by
    intro n m x hn hm
    by_cases hnm : n = m
    · subst hnm; rfl
    · obtain ⟨k, rfl⟩ := d.subinterval_inter_eq_node hnm hn hm
      rw [hseg_node n hn, hseg_node m hm]
  have hf₀_cont : ContinuousOn f₀ d.totalInterval := by
    rw [← d.iUnion_subinterval_eq_total]
    exact Set.continuousOn_piecewiseCover_iUnion (fun _ ↦ isClosed_Icc) hover
      fun n ↦ (continuous_const.add (continuous_const.mul
        ((continuous_id.sub continuous_const).div_const _))).continuousOn
  refine ⟨⟨BoundedContinuousFunction.mkOfCompact
    ⟨fun x : d.totalInterval ↦ f₀ x.1, continuousOn_iff_continuous_domRestrict.mp hf₀_cont⟩,
    fun k ↦ ?_⟩⟩
  have hmem_u : d.x k ∈ ⋃ n : Fin d.N, d.subinterval n :=
    d.iUnion_subinterval_eq_total.symm ▸ mem_totalInterval_x d k
  obtain ⟨n, hn⟩ := mem_iUnion.mp hmem_u
  change Set.piecewiseCover d.subinterval seg 0 (d.x k) = d.y k
  rw [Set.piecewiseCover_of_mem hover hn, hseg_node n hn]

/-- The Read–Bajraktarević operator $T$ on $\mathbb{R} \to \mathbb{R}$ for an RFIF. -/
private noncomputable def rfifOpFun (d : RFIFData) (g : ℝ → ℝ) : ℝ → ℝ :=
  Set.piecewiseCover d.subinterval
    (fun n x ↦ d.F n (d.domainMapInv n x) (g (d.domainMapInv n x))) g

private lemma rfifOpFun_overlap (d : RFIFData) {g : ℝ → ℝ}
    (hg : ∀ k : Fin (d.N + 1), g (d.x k) = d.y k) :
    ∀ ⦃n m : Fin d.N⦄ ⦃x : ℝ⦄, x ∈ d.subinterval n → x ∈ d.subinterval m →
      d.F n (d.domainMapInv n x) (g (d.domainMapInv n x)) =
        d.F m (d.domainMapInv m x) (g (d.domainMapInv m x)) := by
  intro n m x hn hm
  by_cases hnm : n = m
  · subst hnm; rfl
  · obtain ⟨k, rfl⟩ := d.subinterval_inter_eq_node hnm hn hm
    rw [d.F_domainMapInv_node_eq n hg hn, d.F_domainMapInv_node_eq m hg hm]

private lemma rfifOpFun_of_mem {d : RFIFData} {g : ℝ → ℝ}
    (hg : ∀ k : Fin (d.N + 1), g (d.x k) = d.y k) {n : Fin d.N} {x : ℝ}
    (hx : x ∈ d.subinterval n) :
    rfifOpFun d g x = d.F n (d.domainMapInv n x) (g (d.domainMapInv n x)) :=
  Set.piecewiseCover_of_mem (rfifOpFun_overlap d hg) hx

private lemma rfifOpFun_node {d : RFIFData} {g : ℝ → ℝ}
    (hg : ∀ k : Fin (d.N + 1), g (d.x k) = d.y k) (k : Fin (d.N + 1)) :
    rfifOpFun d g (d.x k) = d.y k := by
  have hk_u : d.x k ∈ ⋃ n : Fin d.N, d.subinterval n :=
    d.iUnion_subinterval_eq_total.symm ▸ mem_totalInterval_x d k
  obtain ⟨n, hn⟩ := mem_iUnion.mp hk_u
  rw [rfifOpFun_of_mem hg hn, d.F_domainMapInv_node_eq n hg hn]

private lemma continuousOn_rfifOpFun (d : RFIFData) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g d.totalInterval)
    (hg_node : ∀ k : Fin (d.N + 1), g (d.x k) = d.y k) :
    ContinuousOn (rfifOpFun d g) d.totalInterval := by
  rw [← d.iUnion_subinterval_eq_total]
  refine Set.continuousOn_piecewiseCover_iUnion (fun _ ↦ isClosed_Icc) (rfifOpFun_overlap d hg_node)
    fun n ↦ ?_
  have hmaps : MapsTo (d.domainMapInv n) (d.subinterval n) (d.domainInterval n) :=
    fun _ hx ↦ d.domainMapInv_mem_domainInterval n hx
  have hmaps_tot : MapsTo (d.domainMapInv n) (d.subinterval n) d.totalInterval :=
    fun _ hx ↦ d.domainInterval_subset_total n (hmaps hx)
  have hinv_cont := d.continuousOn_domainMapInv n
  have hpair : ContinuousOn (fun x ↦ (d.domainMapInv n x, g (d.domainMapInv n x)))
      (d.subinterval n) :=
    hinv_cont.prodMk (hg_cont.comp hinv_cont hmaps_tot)
  have hmaps_prod :
      MapsTo (fun x ↦ (d.domainMapInv n x, g (d.domainMapInv n x)))
        (d.subinterval n) (d.domainInterval n ×ˢ univ) :=
    fun x hx ↦ ⟨hmaps hx, mem_univ _⟩
  exact (d.hF_cont n).comp hpair hmaps_prod

/-- Restricted contraction operator on `InterpSpace d`. -/
private noncomputable def rfifOp (d : RFIFData) (g : InterpSpace d) : InterpSpace d :=
  let _ : CompactSpace d.totalInterval := isCompact_iff_compactSpace.mp isCompact_Icc
  ⟨BoundedContinuousFunction.mkOfCompact
    ⟨fun x : d.totalInterval ↦ rfifOpFun d (extendInterp d g) x.1,
      continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_rfifOpFun d (continuousOn_extendInterp g) (extendInterp_x g))⟩,
    fun k ↦ rfifOpFun_node (extendInterp_x g) k⟩

private lemma rfifOp_apply (d : RFIFData) (g : InterpSpace d) (x : d.totalInterval) :
    (rfifOp d g).1 x = rfifOpFun d (extendInterp d g) x.1 :=
  rfl

private noncomputable def betaMax (d : RFIFData) : ℝ≥0 :=
  Finset.univ.sup fun n : Fin d.N ↦ ⟨d.β n, (d.hβ_pos n).le⟩

private lemma le_betaMax (d : RFIFData) (n : Fin d.N) : d.β n ≤ (betaMax d : ℝ) :=
  Subtype.mk_le_mk.mp
    (Finset.le_sup (f := fun m : Fin d.N ↦ (⟨d.β m, (d.hβ_pos m).le⟩ : ℝ≥0)) (Finset.mem_univ n))

private lemma betaMax_lt_one (d : RFIFData) : betaMax d < 1 :=
  (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun n _ ↦
    Subtype.mk_lt_mk.mpr (d.hβ_lt n)

private lemma contractingWith_rfifOp (d : RFIFData) : ContractingWith (betaMax d) (rfifOp d) := by
  refine ⟨betaMax_lt_one d, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq]
  refine (BoundedContinuousFunction.dist_le (mul_nonneg (betaMax d).coe_nonneg dist_nonneg)).mpr
    fun x ↦ ?_
  have hx_u : x.1 ∈ ⋃ n : Fin d.N, d.subinterval n := d.iUnion_subinterval_eq_total.symm ▸ x.2
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx_u
  have hinv_D : d.domainMapInv n x.1 ∈ d.domainInterval n := d.domainMapInv_mem_domainInterval n hn
  have hinv_tot : d.domainMapInv n x.1 ∈ d.totalInterval := d.domainInterval_subset_total n hinv_D
  rw [rfifOp_apply, rfifOp_apply, rfifOpFun_of_mem (extendInterp_x g₁) hn,
    rfifOpFun_of_mem (extendInterp_x g₂) hn, extendInterp_of_mem g₁ hinv_tot,
    extendInterp_of_mem g₂ hinv_tot, Real.dist_eq]
  calc |d.F n (d.domainMapInv n x.1) (g₁.1 ⟨d.domainMapInv n x.1, hinv_tot⟩) -
          d.F n (d.domainMapInv n x.1) (g₂.1 ⟨d.domainMapInv n x.1, hinv_tot⟩)|
      ≤ d.β n * dist (g₁.1 ⟨d.domainMapInv n x.1, hinv_tot⟩)
          (g₂.1 ⟨d.domainMapInv n x.1, hinv_tot⟩) :=
        d.hF_lip n _ hinv_D _ _
    _ ≤ (betaMax d : ℝ) * dist g₁ g₂ :=
        mul_le_mul (le_betaMax d n) (BoundedContinuousFunction.dist_coe_le_dist _)
          dist_nonneg (betaMax d).coe_nonneg

private noncomputable def rfifFixedPoint (d : RFIFData) : InterpSpace d :=
  let _ : Nonempty (InterpSpace d) := nonempty_interpSpace d
  ContractingWith.fixedPoint (rfifOp d) (contractingWith_rfifOp d)

private lemma rfifOp_rfifFixedPoint (d : RFIFData) :
    rfifOp d (rfifFixedPoint d) = rfifFixedPoint d :=
  let _ : Nonempty (InterpSpace d) := nonempty_interpSpace d
  ContractingWith.fixedPoint_isFixedPt (contractingWith_rfifOp d)

namespace RFIFData

/-- The unique recurrent fractal interpolation function $f : [x_0, x_N] \to \mathbb{R}$ associated
with `d : RFIFData` (extended by `0` outside $[x_0, x_N]$). -/
noncomputable def rfifFun (d : RFIFData) (x : ℝ) : ℝ :=
  extendInterp d (rfifFixedPoint d) x

/-- `d.rfifFun` vanishes outside $[x_0, x_N]$. -/
theorem rfifFun_of_notMem (d : RFIFData) {x : ℝ} (hx : x ∉ d.totalInterval) : d.rfifFun x = 0 :=
  extendInterp_of_notMem (rfifFixedPoint d) hx

/-- `d.rfifFun` is continuous on $[x_0, x_N]$. -/
theorem continuousOn_rfifFun (d : RFIFData) : ContinuousOn d.rfifFun d.totalInterval :=
  continuousOn_extendInterp (rfifFixedPoint d)

/-- Interpolation property $f(x_k) = y_k$ for all $k \in \mathrm{Fin}\,(N + 1)$. -/
@[simp]
theorem rfifFun_x (d : RFIFData) (k : Fin (d.N + 1)) : d.rfifFun (d.x k) = d.y k :=
  extendInterp_x (rfifFixedPoint d) k

/-- Branch functional equation $f(x) = F_n(L_n^{-1}(x), f(L_n^{-1}(x)))$ for all $x \in I_n$. -/
theorem rfifFun_eq_domainMapInv (d : RFIFData) (n : Fin d.N) {x : ℝ} (hx : x ∈ d.subinterval n) :
    d.rfifFun x = d.F n (d.domainMapInv n x) (d.rfifFun (d.domainMapInv n x)) := by
  have hx_tot : x ∈ d.totalInterval := d.subinterval_subset_total n hx
  have hinv_tot : d.domainMapInv n x ∈ d.totalInterval :=
    d.domainInterval_subset_total n (d.domainMapInv_mem_domainInterval n hx)
  have hval := congrArg (fun g : InterpSpace d ↦ g.1 ⟨x, hx_tot⟩) (rfifOp_rfifFixedPoint d)
  rw [rfifOp_apply, rfifOpFun_of_mem (extendInterp_x (rfifFixedPoint d)) hx] at hval
  change d.F n (d.domainMapInv n x) (extendInterp d (rfifFixedPoint d) (d.domainMapInv n x)) =
    (rfifFixedPoint d).1 ⟨x, hx_tot⟩ at hval
  simpa only [rfifFun, extendInterp_of_mem (rfifFixedPoint d) hx_tot] using hval.symm

/-- Direct functional equation $f(L_n(u)) = F_n(u, f(u))$ for all $u \in D_n$. -/
theorem rfifFun_domainMap (d : RFIFData) (n : Fin d.N) {u : ℝ} (hu : u ∈ d.domainInterval n) :
    d.rfifFun (d.L n u) = d.F n u (d.rfifFun u) := by
  have hLu : d.L n u ∈ d.subinterval n := (d.hL_bij n).mapsTo hu
  rw [d.rfifFun_eq_domainMapInv n hLu, d.domainMapInv_domainMap n hu]

/-- Self-referential graph equation $\Gamma f|_{I_n} = W_n(\Gamma f|_{D_n})$
for every $n \in \mathrm{Fin}\, N$. -/
theorem graph_subinterval_rfifFun (d : RFIFData) (n : Fin d.N) :
    graph d.rfifFun (d.subinterval n) = d.skewMap n '' graph d.rfifFun (d.domainInterval n) := by
  ext ⟨x, y⟩
  simp only [mem_graph_iff, mem_image, Prod.exists, skewMap_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, rfl⟩
    refine ⟨d.domainMapInv n x, d.rfifFun (d.domainMapInv n x),
      ⟨d.domainMapInv_mem_domainInterval n hx, rfl⟩,
      d.domainMap_domainMapInv n hx, (d.rfifFun_eq_domainMapInv n hx).symm⟩
  · rintro ⟨u, v, ⟨hu, rfl⟩, rfl, rfl⟩
    exact ⟨(d.hL_bij n).mapsTo hu, (d.rfifFun_domainMap n hu).symm⟩

/-- Any function $g$ continuous on $[x_0, x_N]$, interpolating $(x_k, y_k)$, and satisfying
$\Gamma g|_{I_n} = W_n(\Gamma g|_{D_n})$ agrees with `d.rfifFun` on $[x_0, x_N]$. -/
theorem eqOn_rfifFun (d : RFIFData) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g d.totalInterval)
    (hg_x : ∀ k : Fin (d.N + 1), g (d.x k) = d.y k)
    (hg_graph : ∀ n : Fin d.N,
      graph g (d.subinterval n) = d.skewMap n '' graph g (d.domainInterval n)) :
    EqOn g d.rfifFun d.totalInterval := by
  let _ : CompactSpace d.totalInterval := isCompact_iff_compactSpace.mp isCompact_Icc
  let gInt : InterpSpace d :=
    ⟨BoundedContinuousFunction.mkOfCompact
      ⟨fun x : d.totalInterval ↦ g x.1, continuousOn_iff_continuous_domRestrict.mp hg_cont⟩,
      fun k ↦ hg_x k⟩
  have hfix : rfifOp d gInt = gInt := by
    ext x
    have hx_u : x.1 ∈ ⋃ n : Fin d.N, d.subinterval n := d.iUnion_subinterval_eq_total.symm ▸ x.2
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx_u
    have hu_D : d.domainMapInv n x.1 ∈ d.domainInterval n := d.domainMapInv_mem_domainInterval n hn
    have hu_tot : d.domainMapInv n x.1 ∈ d.totalInterval := d.domainInterval_subset_total n hu_D
    have hmem : (x.1, d.F n (d.domainMapInv n x.1) (g (d.domainMapInv n x.1))) ∈
        d.skewMap n '' graph g (d.domainInterval n) :=
      ⟨(d.domainMapInv n x.1, g (d.domainMapInv n x.1)), ⟨hu_D, rfl⟩,
        Prod.ext (d.domainMap_domainMapInv n hn) rfl⟩
    rw [← hg_graph n, mem_graph_iff] at hmem
    dsimp only at hmem
    rw [rfifOp_apply, rfifOpFun_of_mem (extendInterp_x gInt) hn, extendInterp_of_mem gInt hu_tot]
    change d.F n (d.domainMapInv n x.1) (g (d.domainMapInv n x.1)) = g x.1
    exact hmem.2
  have heq : gInt = rfifFixedPoint d :=
    let _ : Nonempty (InterpSpace d) := nonempty_interpSpace d
    ContractingWith.fixedPoint_unique (contractingWith_rfifOp d) hfix
  intro x hx
  have hval := congrArg (fun h : InterpSpace d ↦ h.1 ⟨x, hx⟩) heq
  change g x = d.rfifFun x
  have h1 : g x = gInt.1 ⟨x, hx⟩ := rfl
  have h2 : d.rfifFun x = (rfifFixedPoint d).1 ⟨x, hx⟩ := extendInterp_of_mem (rfifFixedPoint d) hx
  rw [h1, h2]
  exact hval

/-- **Theorem (`thm:existence`, `eq:rfif`)**: there exists a unique continuous function $f$ on
$[x_0, x_N]$ satisfying $f(x_n) = y_n$ for all $0 \le n \le N$ and
$\Gamma f|_{I_n} = W_n(\Gamma f|_{D_n})$ for all $1 \le n \le N$. -/
theorem existsUnique_rfif (d : RFIFData) :
    ∃ f : ℝ → ℝ,
      ContinuousOn f d.totalInterval ∧
      (∀ k : Fin (d.N + 1), f (d.x k) = d.y k) ∧
      (∀ n : Fin d.N,
        graph f (d.subinterval n) = d.skewMap n '' graph f (d.domainInterval n)) ∧
      (∀ g : ℝ → ℝ,
        ContinuousOn g d.totalInterval →
        (∀ k : Fin (d.N + 1), g (d.x k) = d.y k) →
        (∀ n : Fin d.N,
          graph g (d.subinterval n) = d.skewMap n '' graph g (d.domainInterval n)) →
        EqOn g f d.totalInterval) :=
  ⟨d.rfifFun, d.continuousOn_rfifFun, d.rfifFun_x, d.graph_subinterval_rfifFun,
    fun _ hc hx hg ↦ d.eqOn_rfifFun hc hx hg⟩

end RFIFData

end ExistenceAndUniqueness

section GenAffineResults

namespace GenAffineRFIF

/-- Explicit inverse formula $L_n^{-1}(x) = (x - b_n) / a_n$ for $x \in I_n$. -/
theorem domainMapInv_eq (g : GenAffineRFIF) (n : Fin g.N) {x : ℝ}
    (hx : x ∈ g.toRFIFData.subinterval n) :
    g.toRFIFData.domainMapInv n x = (x - g.b n) / g.a n := by
  have hL : g.L n (g.toRFIFData.domainMapInv n x) = x :=
    g.toRFIFData.domainMap_domainMapInv n hx
  rw [g.hL_eq] at hL
  exact eq_div_of_mul_eq (g.a_ne_zero n) (by linarith)

/-- **Equation (`eq:RFIF-Rec-Expression`)**: for every generalized affine RFIF $f$,
$f(L_n(x)) = S_n(x) f(x) + q_n(x)$ for all $x \in D_n$ and $n \in \mathrm{Fin}\, N$. -/
theorem rfifFun_domainMap_eq (g : GenAffineRFIF) (n : Fin g.N) {u : ℝ}
    (hu : u ∈ g.toRFIFData.domainInterval n) :
    g.toRFIFData.rfifFun (g.L n u) = g.S n u * g.toRFIFData.rfifFun u + g.q n u := by
  rw [g.toRFIFData.rfifFun_domainMap n hu, g.hF_eq]

/-- Uniform bound on $|f|$ over $[x_0, x_N]$, needed for bounding error terms. -/
theorem exists_bound_rfifFun (g : GenAffineRFIF) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ g.toRFIFData.totalInterval, |g.toRFIFData.rfifFun x| ≤ M := by
  have hcomp : IsCompact g.toRFIFData.totalInterval := isCompact_Icc
  have hcont : ContinuousOn (fun x ↦ |g.toRFIFData.rfifFun x|) g.toRFIFData.totalInterval :=
    g.toRFIFData.continuousOn_rfifFun.abs
  have hne : g.toRFIFData.totalInterval.Nonempty :=
    ⟨g.x 0, left_mem_Icc.mpr g.toRFIFData.x_zero_lt_last.le⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  exact ⟨|g.toRFIFData.rfifFun x₀|, abs_nonneg _, fun x hx ↦ hmax hx⟩

/-- Construct `RFIFData` from generalized affine data $(a_n, b_n, S_n, q_n)$. -/
@[expose]
noncomputable def mkRFIFDataOfAffine
    (N : ℕ) (hN : 2 ≤ N) (x : Fin (N + 1) → ℝ) (hx : StrictMono x) (y : Fin (N + 1) → ℝ)
    (l r : Fin N → Fin (N + 1)) (hlr : ∀ n : Fin N, l n < r n)
    (a b : Fin N → ℝ) (S q : Fin N → ℝ → ℝ)
    (hL_bij : ∀ n : Fin N,
      BijOn (fun u ↦ a n * u + b n) (Icc (x (l n)) (x (r n))) (Icc (x n.castSucc) (x n.succ)))
    (ha_lt : ∀ n : Fin N, |a n| < 1)
    (hW_interp : ∀ n : Fin N,
      (fun p : ℝ × ℝ ↦ (a n * p.1 + b n, S n p.1 * p.2 + q n p.1)) ''
        {(x (l n), y (l n)), (x (r n), y (r n))} =
        {(x n.castSucc, y n.castSucc), (x n.succ, y n.succ)})
    (hS : ∀ n : Fin N, ContinuousOn (S n) (Icc (x (l n)) (x (r n))) ∧
      ∀ u ∈ Icc (x (l n)) (x (r n)), |S n u| < 1)
    (hq : ∀ n : Fin N, ContinuousOn (q n) (Icc (x (l n)) (x (r n)))) : RFIFData :=
  let hsup : ∀ n : Fin N,
      ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ u ∈ Icc (x (l n)) (x (r n)), |S n u| ≤ β := fun n ↦ by
    obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
      ⟨x (l n), left_mem_Icc.mpr (hx (hlr n)).le⟩ (hS n).1.abs
    exact ⟨max (|S n u₀|) (1 / 2), lt_max_of_lt_right (by norm_num),
      max_lt ((hS n).2 u₀ hu₀) (by norm_num), fun u hu ↦ (hmax hu).trans (le_max_left _ _)⟩
  { N := N
    hN := hN
    x := x
    hx := hx
    y := y
    l := l
    r := r
    hlr := hlr
    L := fun n u ↦ a n * u + b n
    F := fun n u v ↦ S n u * v + q n u
    β := fun n ↦ (hsup n).choose
    hβ_pos := fun n ↦ (hsup n).choose_spec.1
    hβ_lt := fun n ↦ (hsup n).choose_spec.2.1
    hL_cont := fun n ↦ ((continuous_const.mul continuous_id).add continuous_const).continuousOn
    hL_bij := hL_bij
    hL_contract := fun n ↦ ⟨|a n|, abs_nonneg _, ha_lt n, fun u _ v _ ↦ by
      rw [show a n * u + b n - (a n * v + b n) = a n * (u - v) by ring, abs_mul]⟩
    hF_cont := fun n ↦ by
      have hSc : ContinuousOn (fun p : ℝ × ℝ ↦ S n p.1) (Icc (x (l n)) (x (r n)) ×ˢ univ) :=
        (hS n).1.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
      have hqc : ContinuousOn (fun p : ℝ × ℝ ↦ q n p.1) (Icc (x (l n)) (x (r n)) ×ˢ univ) :=
        (hq n).comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
      exact (hSc.mul continuous_snd.continuousOn).add hqc
    hF_lip := fun n u hu y₁ y₂ ↦ by
      rw [show S n u * y₁ + q n u - (S n u * y₂ + q n u) = S n u * (y₁ - y₂) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hsup n).choose_spec.2.2 u hu) (abs_nonneg _)
    hW_interp := hW_interp }

/-- Construct a `GenAffineRFIF` from generalized affine data satisfying (A1)--(A4). -/
noncomputable def mkOfAffine
    (N : ℕ) (hN : 2 ≤ N) (x : Fin (N + 1) → ℝ) (hx : StrictMono x) (y : Fin (N + 1) → ℝ)
    (l r : Fin N → Fin (N + 1)) (hlr : ∀ n : Fin N, l n < r n)
    (a b : Fin N → ℝ) (S q : Fin N → ℝ → ℝ)
    (hL_bij : ∀ n : Fin N,
      BijOn (fun u ↦ a n * u + b n) (Icc (x (l n)) (x (r n))) (Icc (x n.castSucc) (x n.succ)))
    (ha_lt : ∀ n : Fin N, |a n| < 1)
    (hW_interp : ∀ n : Fin N,
      (fun p : ℝ × ℝ ↦ (a n * p.1 + b n, S n p.1 * p.2 + q n p.1)) ''
        {(x (l n), y (l n)), (x (r n), y (r n))} =
        {(x n.castSucc, y n.castSucc), (x n.succ, y n.succ)})
    (hA1 : ∀ n : Fin N, x n.succ - x n.castSucc = (x (Fin.last N) - x 0) / N)
    (hA2 : ∀ n : Fin N,
      ContinuousOn (S n) (Icc (x (l n)) (x (r n))) ∧
        BoundedVariationOn (S n) (Icc (x (l n)) (x (r n))) ∧
        ∀ u ∈ Icc (x (l n)) (x (r n)), |S n u| < 1)
    (hA3 : ∀ n : Fin N,
      ContinuousOn (q n) (Icc (x (l n)) (x (r n))) ∧
        BoundedVariationOn (q n) (Icc (x (l n)) (x (r n))))
    (hA4 : ∀ r₀ :
      Fin (mkRFIFDataOfAffine N hN x hx y l r hlr a b S q hL_bij ha_lt hW_interp
        (fun n ↦ ⟨(hA2 n).1, (hA2 n).2.2⟩) (fun n ↦ (hA3 n).1)).sccCount,
      ∃ T : ℕ, 2 ≤ T ∧
        ∀ n ∈ (mkRFIFDataOfAffine N hN x hx y l r hlr a b S q hL_bij ha_lt hW_interp
          (fun n ↦ ⟨(hA2 n).1, (hA2 n).2.2⟩) (fun n ↦ (hA3 n).1)).scc r₀,
          (x (r n) - x (l n)) / (x n.succ - x n.castSucc) = (T : ℝ)) :
    GenAffineRFIF where
  toRFIFData := mkRFIFDataOfAffine N hN x hx y l r hlr a b S q hL_bij ha_lt hW_interp
    (fun n ↦ ⟨(hA2 n).1, (hA2 n).2.2⟩) (fun n ↦ (hA3 n).1)
  a := a
  b := b
  S := S
  q := q
  hL_eq := fun _ _ ↦ rfl
  hF_eq := fun _ _ _ ↦ rfl
  hA1 := hA1
  hA2 := hA2
  hA3 := hA3
  hA4 := hA4

end GenAffineRFIF

end GenAffineResults

end Papers.arxiv_2510_02754
