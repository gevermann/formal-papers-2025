module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Berenbrink, Robert Elsässer, Tom
   Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald, "(Almost)
   Perfect Discrete Iterative Load Balancing", arXiv:2510.15473 (v1),
   https://arxiv.org/abs/2510.15473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15473.Model
public import Papers.arxiv_2510_15473.HeightProcess
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

/-!
# Height-Sensitive Negative Association

Formalizes Section 4.1 of `arXiv:2510.15473v1`: height-sensitive negative
association for the height-sensitive load balancing process (`hsRun`) with fixed matching
sequence `M` and fair mutually independent shuffling coins. All proofs use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_15473.hsRun_negAssoc_prod_le`: product weight upper bound across rounds
  `t₁ ≤ t₂` over any `coinFiltration coins t₁`-measurable event `A`.
* `Papers.arxiv_2510_15473.hsRun_negAssoc_inter`: specialization to target set `D : Finset V`.
* `Papers.arxiv_2510_15473.hsRun_negAssoc_cond`: conditional negative association on a general
  `coinFiltration coins t₁`-measurable event `A ⊆ {ω | (hsRun ... t₁).loc = w₁}`.
* `Papers.arxiv_2510_15473.hsRun_negAssoc_cond_loc`: conditional negative association given
  location vector `W^{(t₁)} = w₁`.
* `Papers.arxiv_2510_15473.hsRun_negAssoc_zero`: unconditional negative association from round
  `0`.

## Source correspondence

* Section 4.1, Equations `\eqref{eq:Z-Mar}`–`\eqref{eq:corr}` in
  `Camera-Ready-arXiv-long.tex`.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal

namespace Papers.arxiv_2510_15473

section ValidConfigAndMeasurability

private lemma validConfig_height_le_card {V T : Type*} [Finite V] [Fintype T]
    {cfg : TokenConfig V T} (hv : IsValidConfig cfg) (i : T) :
    cfg.height i ≤ Fintype.card T := by
  have := Fintype.ofFinite V
  have hi := ((isValidConfig_def cfg).mp hv).1 i
  calc
    cfg.height i ≤ cfg.load (cfg.loc i) := hi.2
    _ ≤ ∑ u : V, cfg.load u :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    _ = Fintype.card T := TokenConfig.sum_load cfg

private lemma finite_validConfig {V T : Type*} [Finite V] [Fintype T] :
    Finite {c : TokenConfig V T // IsValidConfig c} := by
  refine Finite.of_injective
    (f := fun c : {c : TokenConfig V T // IsValidConfig c} ↦
      (c.1.loc, fun i ↦ (⟨c.1.height i,
        Nat.lt_succ_of_le (validConfig_height_le_card c.2 i)⟩ : Fin (Fintype.card T + 1)))) ?_
  intro c₁ c₂ h
  exact Subtype.ext (TokenConfig.ext (Prod.ext_iff.mp h).1
    (funext fun i ↦ congrArg Fin.val (congrFun (Prod.ext_iff.mp h).2 i)))

private lemma measurableSet_coinFiltration_hsRun_pred {V T Ω : Type*} [Finite V] [Fintype T]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀)
    (t : ℕ) (P : TokenConfig V T → Prop) :
    MeasurableSet[coinFiltration coins t]
      {ω | P (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t)} := by
  classical
  have : Finite {c : TokenConfig V T // IsValidConfig c} := finite_validConfig
  have : Finite {c : {c : TokenConfig V T // IsValidConfig c} // P c.1} :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have hset : {ω | P (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t)} =
      ⋃ c : {c : {c : TokenConfig V T // IsValidConfig c} // P c.1},
        {ω | hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t = c.1.1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    refine ⟨fun hP ↦ ?_, ?_⟩
    · have hv := hsRun_preserves_isValidConfig M hM (fun s e h ↦ coins s e h ω) hvalid t
      exact ⟨hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t, hv, hP, rfl⟩
    · rintro ⟨c, _, hP, heq⟩
      rwa [heq]
  rw [hset]
  exact MeasurableSet.iUnion fun c ↦
    measurableSet_coinFiltration_hsRun M hM coins cfg₀ t c.1.1

private lemma measurable_hsRun_comp {V T Ω : Type*} [Finite V] [Fintype T] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hmeas : ∀ t e h, Measurable (coins t e h))
    (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀) (t : ℕ) (F : TokenConfig V T → ℝ) :
    Measurable (fun ω ↦ F (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t)) := fun s _ ↦
  coinFiltration_le hmeas t _
    (measurableSet_coinFiltration_hsRun_pred M hM coins cfg₀ hvalid t (fun c ↦ F c ∈ s))

private lemma integrable_hsRun_comp {V T Ω : Type*} [Finite V] [Fintype T] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : ∀ t e h, Measurable (coins t e h)) (cfg₀ : TokenConfig V T)
    (hvalid : IsValidConfig cfg₀) (t : ℕ) (F : TokenConfig V T → ℝ) :
    Integrable (fun ω ↦ F (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t)) P := by
  classical
  have : Finite {c : TokenConfig V T // IsValidConfig c} := finite_validConfig
  have : Fintype {c : TokenConfig V T // IsValidConfig c} := Fintype.ofFinite _
  refine Integrable.of_bound
    (measurable_hsRun_comp M hM hmeas cfg₀ hvalid t F).aestronglyMeasurable
    (∑ c : {c : TokenConfig V T // IsValidConfig c}, ‖F c.1‖)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hv := hsRun_preserves_isValidConfig M hM (fun s e h ↦ coins s e h ω) hvalid t
  exact Finset.single_le_sum (f := fun c : {c : TokenConfig V T // IsValidConfig c} ↦ ‖F c.1‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ⟨_, hv⟩)

end ValidConfigAndMeasurability

section BalancingMatrixWeights

private noncomputable def hsWeight {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (t₂ r : ℕ) (f : V → ℝ) (u : V) : ℝ :=
  ∑ v : V, matrixProd (fun s ↦ balancingMatrix (M s)) (r + 1) t₂ u v * f v

private lemma hsWeight_self {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (t₂ : ℕ) (f : V → ℝ) (u : V) :
    hsWeight M t₂ t₂ f u = f u := by
  simp [hsWeight, Matrix.one_apply]

private lemma hsWeight_nonneg {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M : ℕ → Subgraph G} (hM : ∀ t, (M t).IsMatching) (t₂ r : ℕ) {f : V → ℝ}
    (hf : ∀ v, 0 ≤ f v) (u : V) : 0 ≤ hsWeight M t₂ r f u := by
  have hds := (mem_doublyStochastic_iff_sum.mp
    (matrixProd_mem_doublyStochastic (fun s ↦ balancingMatrix_mem_doublyStochastic (hM s))
      (r + 1) t₂)).1
  exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (hds u v) (hf v)

private lemma hsWeight_step {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : ℕ → Subgraph G) {t₂ r : ℕ} (hr : r < t₂) (f : V → ℝ) (u : V) :
    hsWeight M t₂ r f u =
      ∑ w : V, balancingMatrix (M (r + 1)) u w * hsWeight M t₂ (r + 1) f w := by
  simp only [hsWeight]
  rw [matrixProd_succ_left _ (by omega : r + 1 ≤ t₂)]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

private lemma sum_balancingMatrix_mul_of_not_mem {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M' : Subgraph G} {u : V} (hu : u ∉ M'.support) (g' : V → ℝ) :
    ∑ w : V, balancingMatrix M' u w * g' w = g' u := by
  rw [Finset.sum_eq_single u]
  · rw [balancingMatrix_self_of_not_mem hu, one_mul]
  · intro w _ hwu
    have hnot : ¬ M'.Adj u w := fun h ↦ hu ((Subgraph.mem_support M').mpr ⟨w, h⟩)
    rw [balancingMatrix_of_ne_of_not_adj hwu.symm hnot, zero_mul]
  · simp

private lemma sum_balancingMatrix_mul_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M' : Subgraph G} (hM' : M'.IsMatching) {u v : V} (huv : M'.Adj u v) (g' : V → ℝ) :
    ∑ w : V, balancingMatrix M' u w * g' w = (g' u + g' v) / 2 := by
  classical
  have hu : u ∈ M'.support := (Subgraph.mem_support M').mpr ⟨v, huv⟩
  have huniq := matching_partner_exists_unique hM' hu
  have hvu : v ≠ u := (M'.adj_sub huv).ne.symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hv_er : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
  rw [← Finset.add_sum_erase _ _ hv_er]
  have hzero : ∑ w ∈ (Finset.univ.erase u).erase v, balancingMatrix M' u w * g' w = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hnot : ¬ M'.Adj u w := fun h ↦ hwv (huniq.unique h huv)
    rw [balancingMatrix_of_ne_of_not_adj hwu.symm hnot, zero_mul]
  rw [hzero, add_zero, balancingMatrix_self_of_mem hu, balancingMatrix_of_adj huv]
  ring

end BalancingMatrixWeights

section CombinatorialStep

private lemma hsMovePos_loc_eq_or_adj {V T : Type*} [Fintype T] {G : SimpleGraph V}
    (M' : Subgraph G) (hM' : M'.IsMatching) (cfg : TokenConfig V T) (i : T) :
    (hsMovePos M' hM' cfg i).1 = cfg.loc i ∨
      M'.Adj (cfg.loc i) (hsMovePos M' hM' cfg i).1 := by
  by_cases hu : cfg.loc i ∈ M'.support
  · obtain ⟨v, huv, _⟩ := matching_partner_exists_unique hM' hu
    rw [hsMovePos_of_adj hM' cfg huv]
    split_ifs <;> simp [huv]
  · rw [hsMovePos_of_not_mem hM' cfg hu]
    exact Or.inl rfl

private lemma hsMovePos_move_gt {V T : Type*} [Fintype T] {G : SimpleGraph V} {M' : Subgraph G}
    (hM' : M'.IsMatching) {cfg : TokenConfig V T} {i : T} {w : V}
    (hw : (hsMovePos M' hM' cfg i).1 = w) (hadj : M'.Adj (cfg.loc i) w) :
    cfg.load w < (hsMovePos M' hM' cfg i).2 := by
  rw [hsMovePos_of_adj hM' cfg hadj] at hw ⊢
  split_ifs at hw with hle hh
  · exact absurd hw (M'.adj_sub hadj).ne
  · simp only [hle, hh, ↓reduceIte]
    omega
  · exact absurd hw (M'.adj_sub hadj).ne

private lemma hsMovePos_inj_of_isValidConfig {V T : Type*} [Fintype T] {G : SimpleGraph V}
    {M' : Subgraph G} (hM' : M'.IsMatching) {cfg : TokenConfig V T} (hv : IsValidConfig cfg) :
    Function.Injective (hsMovePos M' hM' cfg) := by
  obtain ⟨hb, hinj⟩ := (isValidConfig_def cfg).mp hv
  intro i j hij
  rcases eq_or_ne (cfg.loc i) (cfg.loc j) with hloc | hne
  · refine hinj i j hloc ?_
    by_cases hu : cfg.loc i ∈ M'.support
    · obtain ⟨v, huv, _⟩ := matching_partner_exists_unique hM' hu
      rw [hsMovePos_of_adj hM' cfg huv, hsMovePos_of_adj hM' cfg (hloc ▸ huv), ← hloc] at hij
      by_cases hle : cfg.load v ≤ cfg.load (cfg.loc i)
      · simp only [hle, ↓reduceIte] at hij
        split_ifs at hij
        · exact (Prod.mk.inj hij).2
        · exact absurd (Prod.mk.inj hij).1 (M'.adj_sub huv).ne
        · exact absurd (Prod.mk.inj hij).1.symm (M'.adj_sub huv).ne
        · have h2 := (Prod.mk.inj hij).2
          omega
      · simp only [hle, ↓reduceIte] at hij
        exact (Prod.mk.inj hij).2
    · rw [hsMovePos_of_not_mem hM' cfg hu, hsMovePos_of_not_mem hM' cfg (hloc ▸ hu)] at hij
      exact (Prod.mk.inj hij).2
  · rcases hsMovePos_loc_eq_or_adj M' hM' cfg i with hi | hi <;>
      rcases hsMovePos_loc_eq_or_adj M' hM' cfg j with hj | hj
    · exact absurd (hi.symm.trans ((congrArg Prod.fst hij).trans hj)) hne
    · have h1 := (hsMovePos_snd_le M' hM' cfg i).trans (hb i).2
      have h2 := hsMovePos_move_gt hM' ((congrArg Prod.fst hij).symm.trans hi)
        (((congrArg Prod.fst hij).symm.trans hi) ▸ hj)
      rw [hij] at h1
      omega
    · have h1 := (hsMovePos_snd_le M' hM' cfg j).trans (hb j).2
      have h2 := hsMovePos_move_gt hM' ((congrArg Prod.fst hij).trans hj)
        (((congrArg Prod.fst hij).trans hj) ▸ hi)
      rw [hij] at h2
      omega
    · exact absurd ((matching_partner_exists_unique hM' ((Subgraph.mem_support M').mpr
        ⟨cfg.loc i, hi.symm⟩)).unique hi.symm ((congrArg Prod.fst hij) ▸ hj.symm)) hne

private noncomputable def hsKey {V T : Type*} [Fintype T] {G : SimpleGraph V} (M' : Subgraph G)
    (hM' : M'.IsMatching) (cfg : TokenConfig V T) (i : T) : Sym2 V × ℕ := by
  classical
  exact
    let p := hsMovePos M' hM' cfg i
    if hp : p.1 ∈ M'.support then
      (s(p.1, (matching_partner_exists_unique hM' hp).choose), p.2)
    else (s(p.1, p.1), p.2)

private noncomputable def hsTokenVal {V T : Type*} [Fintype T] {G : SimpleGraph V}
    (M' : Subgraph G) (hM' : M'.IsMatching) (cfg : TokenConfig V T) (g' : V → ℝ) (i : T)
    (c : Bool) : ℝ := by
  classical
  exact
    let p := hsMovePos M' hM' cfg i
    if hp : p.1 ∈ M'.support then
      let v := (matching_partner_exists_unique hM' hp).choose
      g' (if c then v else p.1)
    else g' p.1

private lemma hsTokenVal_nonneg {V T : Type*} [Fintype T] {G : SimpleGraph V} (M' : Subgraph G)
    (hM' : M'.IsMatching) (cfg : TokenConfig V T) {g' : V → ℝ} (hg' : ∀ w, 0 ≤ g' w) (i : T)
    (c : Bool) : 0 ≤ hsTokenVal M' hM' cfg g' i c := by
  classical
  dsimp only [hsTokenVal]
  split_ifs <;> exact hg' _

private lemma hsStep_stay_eq {V T : Type*} [Fintype T] {G : SimpleGraph V} (M' : Subgraph G)
    (hM' : M'.IsMatching) (coin : Sym2 V → ℕ → Bool) (cfg : TokenConfig V T) {i : T}
    (hnot : (hsMovePos M' hM' cfg i).1 ∉ M'.support) :
    (hsStep M' hM' coin cfg).loc i = cfg.loc i ∧ cfg.loc i ∉ M'.support := by
  have hloc : (hsMovePos M' hM' cfg i).1 = cfg.loc i := by
    rcases hsMovePos_loc_eq_or_adj M' hM' cfg i with h | h
    · exact h
    · exact absurd ((Subgraph.mem_support M').mpr ⟨cfg.loc i, h.symm⟩) hnot
  refine ⟨?_, hloc ▸ hnot⟩
  rw [hsStep_loc_eq]
  dsimp only
  rw [hsShuffleLoc_of_not_mem hM' coin hnot, hloc]

private lemma hsStep_mov_eq_hsTokenVal {V T : Type*} [Fintype T] {G : SimpleGraph V}
    (M' : Subgraph G) (hM' : M'.IsMatching) (coin : Sym2 V → ℕ → Bool) (cfg : TokenConfig V T)
    (g' : V → ℝ) {i : T} (hs : (hsMovePos M' hM' cfg i).1 ∈ M'.support)
    {k : Sym2 V × ℕ} (hk : hsKey M' hM' cfg i = k) :
    g' ((hsStep M' hM' coin cfg).loc i) = hsTokenVal M' hM' cfg g' i (coin k.1 k.2) := by
  classical
  have hadj : M'.Adj (hsMovePos M' hM' cfg i).1
      (matching_partner_exists_unique hM' hs).choose :=
    (matching_partner_exists_unique hM' hs).choose_spec.1
  have hk_eq : k = (s((hsMovePos M' hM' cfg i).1,
      (matching_partner_exists_unique hM' hs).choose), (hsMovePos M' hM' cfg i).2) := by
    rw [← hk]
    simp [hsKey, hs]
  rw [hk_eq, hsStep_loc_eq]
  dsimp only [hsTokenVal]
  rw [hsShuffleLoc_of_adj hM' coin hadj]
  simp [hs]

private lemma hsKey_fiber_bound {V T : Type*} [Fintype V] [Fintype T] {G : SimpleGraph V}
    (M' : Subgraph G) (hM' : M'.IsMatching) {cfg : TokenConfig V T} (hv : IsValidConfig cfg)
    (g' : V → ℝ) {F : Finset T} (hF_ne : F.Nonempty)
    (hF_mov : ∀ i ∈ F, (hsMovePos M' hM' cfg i).1 ∈ M'.support)
    {k : Sym2 V × ℕ} (hF_key : ∀ i ∈ F, hsKey M' hM' cfg i = k) :
    (1 / 2 : ℝ) *
        ((∏ i ∈ F, hsTokenVal M' hM' cfg g' i true) +
         (∏ i ∈ F, hsTokenVal M' hM' cfg g' i false)) ≤
      ∏ i ∈ F, (∑ w : V, balancingMatrix M' (cfg.loc i) w * g' w) := by
  classical
  obtain ⟨i₀, hi₀_F⟩ := hF_ne
  have hsupp₀ : (hsMovePos M' hM' cfg i₀).1 ∈ M'.support := hF_mov i₀ hi₀_F
  have hi₀_k : hsKey M' hM' cfg i₀ = k := hF_key i₀ hi₀_F
  set u := (hsMovePos M' hM' cfg i₀).1
  set h' := (hsMovePos M' hM' cfg i₀).2
  set v := (matching_partner_exists_unique hM' hsupp₀).choose
  have huv : M'.Adj u v := (matching_partner_exists_unique hM' hsupp₀).choose_spec.1
  have hsupp_v : v ∈ M'.support := (Subgraph.mem_support M').mpr ⟨u, huv.symm⟩
  have hpart_v : (matching_partner_exists_unique hM' hsupp_v).choose = u :=
    ((matching_partner_exists_unique hM' hsupp_v).choose_spec.2 u huv.symm).symm
  have hk_eq : k = (s(u, v), h') := by
    rw [← hi₀_k]
    simp [hsKey, hsupp₀, u, v, h']
  have hmem_pair : ∀ j ∈ F,
      ((hsMovePos M' hM' cfg j).1 = u ∨ (hsMovePos M' hM' cfg j).1 = v) ∧
      (hsMovePos M' hM' cfg j).2 = h' := by
    intro j hj
    have hj_k : hsKey M' hM' cfg j = k := hF_key j hj
    have hsuppj : (hsMovePos M' hM' cfg j).1 ∈ M'.support := hF_mov j hj
    set u_j := (hsMovePos M' hM' cfg j).1
    set v_j := (matching_partner_exists_unique hM' hsuppj).choose
    have hj_eq : (s(u_j, v_j), (hsMovePos M' hM' cfg j).2) = (s(u, v), h') := by
      rw [← hk_eq, ← hj_k]
      simp [hsKey, hsuppj, u_j, v_j]
    have hs_eq : s(u_j, v_j) = s(u, v) := (Prod.ext_iff.mp hj_eq).1
    have hh_eq : (hsMovePos M' hM' cfg j).2 = h' := (Prod.ext_iff.mp hj_eq).2
    rcases Sym2.eq_iff.mp hs_eq with ⟨hu_eq, _⟩ | ⟨hu_eq, _⟩
    · exact ⟨Or.inl hu_eq, hh_eq⟩
    · exact ⟨Or.inr hu_eq, hh_eq⟩
  have hgprev :
      ∀ j ∈ F, ∑ w : V, balancingMatrix M' (cfg.loc j) w * g' w = (g' u + g' v) / 2 := by
    intro j hj
    have hloc_uv : cfg.loc j = u ∨ cfg.loc j = v := by
      rcases hsMovePos_loc_eq_or_adj M' hM' cfg j with h | h
      · rw [← h]
        exact (hmem_pair j hj).1
      · rcases (hmem_pair j hj).1 with hu_eq | hv_eq
        · rw [hu_eq] at h
          exact Or.inr ((matching_partner_exists_unique hM' hsupp₀).unique h.symm huv)
        · rw [hv_eq] at h
          exact Or.inl ((matching_partner_exists_unique hM' hsupp_v).unique h.symm huv.symm)
    rcases hloc_uv with hloc | hloc
    · rw [hloc, sum_balancingMatrix_mul_of_adj hM' huv]
    · rw [hloc, sum_balancingMatrix_mul_of_adj hM' huv.symm, add_comm]
  have hval_u : ∀ c : Bool, hsTokenVal M' hM' cfg g' i₀ c = g' (if c then v else u) := fun c ↦ by
    simp [hsTokenVal, hsupp₀, u, v]
  by_cases huniq : ∀ j ∈ F, j = i₀
  · have hF : F = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi₀_F, huniq⟩
    rw [hF, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
      hval_u true, hval_u false, hgprev i₀ hi₀_F]
    simp only [↓reduceIte, Bool.false_eq_true]
    linarith
  · push Not at huniq
    obtain ⟨j₁, hj₁_F, hj₁_ne⟩ := huniq
    have hj₁_v : (hsMovePos M' hM' cfg j₁).1 = v := by
      refine (hmem_pair j₁ hj₁_F).1.resolve_left fun hu_eq ↦ hj₁_ne ?_
      exact hsMovePos_inj_of_isValidConfig hM' hv (Prod.ext hu_eq (hmem_pair j₁ hj₁_F).2)
    have hF : F = {i₀, j₁} := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hj
        rcases (hmem_pair j hj).1 with hu_eq | hv_eq
        · exact Or.inl (hsMovePos_inj_of_isValidConfig hM' hv
            (Prod.ext hu_eq (hmem_pair j hj).2))
        · exact Or.inr (hsMovePos_inj_of_isValidConfig hM' hv
            (Prod.ext (hv_eq.trans hj₁_v.symm)
              ((hmem_pair j hj).2.trans (hmem_pair j₁ hj₁_F).2.symm)))
      · rintro (rfl | rfl) <;> assumption
    have hval_v : ∀ c : Bool, hsTokenVal M' hM' cfg g' j₁ c = g' (if c then u else v) :=
      fun c ↦ by
        simp [hsTokenVal, hj₁_v, hsupp_v, hpart_v]
    have hne' : i₀ ≠ j₁ := hj₁_ne.symm
    rw [hF, Finset.prod_pair hne', Finset.prod_pair hne', Finset.prod_pair hne',
      hval_u true, hval_u false, hval_v true, hval_v false,
      hgprev i₀ hi₀_F, hgprev j₁ hj₁_F]
    simp only [↓reduceIte, Bool.false_eq_true]
    nlinarith [sq_nonneg (g' u - g' v)]

end CombinatorialStep

section CoinProductIntegral

private lemma measure_coin_eq_half {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {coins : ℕ → Sym2 V → ℕ → Ω → Bool}
    (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (t : ℕ) (e : Sym2 V) (h : ℕ) (b : Bool) :
    P (coins t e h ⁻¹' {b}) = (1 / 2 : ℝ≥0∞) := by
  have hr : P.real (coins t e h ⁻¹' {b}) = 1 / 2 := by
    cases b
    · rw [show coins t e h ⁻¹' {false} = (coins t e h ⁻¹' {true})ᶜ by ext; simp,
        measureReal_compl ((hmeas t e h) (MeasurableSet.singleton true)), probReal_univ]
      change 1 - P.real {ω | coins t e h ω = true} = 1 / 2
      rw [hfair t e h]
      norm_num
    · exact hfair t e h
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def, hr,
    ENNReal.ofReal_div_of_pos two_pos]
  norm_num

private lemma measureReal_coin_succ_finset_inter {V Ω : Type*} [MeasurableSpace Ω]
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    (r : ℕ) (K : Finset (Sym2 V × ℕ)) (b : K → Bool) {E : Set Ω}
    (hE : MeasurableSet[coinFiltration coins r] E) :
    P.real (E ∩ ⋂ k : K, {ω | coins (r + 1) k.1.1 k.1.2 ω = b k}) =
      (1 / 2 : ℝ) ^ K.card * P.real E := by
  classical
  let S : Set (ℕ × Sym2 V × ℕ) :=
    (fun k : Sym2 V × ℕ ↦ (r + 1, k.1, k.2)) '' (K : Set (Sym2 V × ℕ))
  let T_set : Set (ℕ × Sym2 V × ℕ) := {p | p.1 ≤ r}
  have hST : Disjoint S T_set := Set.disjoint_left.mpr fun p hpS hpT ↦ by
    obtain ⟨k, _, rfl⟩ := hpS
    exact absurd hpT (by simp [T_set])
  have hind_set := hind.indepFun_set S T_set hST fun p ↦ hmeas p.1 p.2.1 p.2.2
  have hleT : coinFiltration coins r ≤
      MeasurableSpace.comap
        (fun ω (p : T_set) ↦ coins p.1.1 p.1.2.1 p.1.2.2 ω) inferInstance := by
    rw [coinFiltration_def]
    refine iSup_le fun s ↦ iSup_le fun e' ↦ iSup_le fun h' ↦ ?_
    rw [show coins s.1 e' h' = (fun f : T_set → Bool ↦ f ⟨(s.1, e', h'), s.2⟩) ∘
        (fun ω (p : T_set) ↦ coins p.1.1 p.1.2.1 p.1.2.2 ω) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  have hind_m : Indep
      (MeasurableSpace.comap (fun ω (p : S) ↦ coins p.1.1 p.1.2.1 p.1.2.2 ω) inferInstance)
      (coinFiltration coins r) P :=
    indep_of_indep_of_le hind_set le_rfl hleT
  let AK : Set Ω := ⋂ k : K, {ω | coins (r + 1) k.1.1 k.1.2 ω = b k}
  have hAK_m : MeasurableSet[
      MeasurableSpace.comap
        (fun ω (p : S) ↦ coins p.1.1 p.1.2.1 p.1.2.2 ω) inferInstance] AK := by
    refine MeasurableSet.iInter fun k ↦ ?_
    have hkS : (r + 1, k.1.1, k.1.2) ∈ S := ⟨k.1, k.2, rfl⟩
    refine ⟨(fun f : S → Bool ↦ f ⟨(r + 1, k.1.1, k.1.2), hkS⟩) ⁻¹' {b k},
      (measurable_pi_apply _) (MeasurableSet.singleton (b k)), rfl⟩
  have h_inter : P (E ∩ AK) = P AK * P E := by
    rw [Set.inter_comm]
    exact (hind_m.indepSet_of_measurableSet hAK_m hE).measure_inter_eq_mul
  let S_fin : Finset (ℕ × Sym2 V × ℕ) := K.image fun k ↦ (r + 1, k.1, k.2)
  let b' (p : ℕ × Sym2 V × ℕ) : Bool :=
    if hk : (p.2.1, p.2.2) ∈ K then b ⟨(p.2.1, p.2.2), hk⟩ else true
  have hAK_eq : AK = ⋂ p ∈ S_fin, coins p.1 p.2.1 p.2.2 ⁻¹' {b' p} := by
    ext ω
    simp only [AK, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      S_fin, Finset.mem_image, forall_exists_index, and_imp]
    constructor
    · intro hω p k hk rfl
      simpa [b', hk] using hω ⟨k, hk⟩
    · intro hω ⟨k, hk⟩
      simpa [b', hk] using hω (r + 1, k.1, k.2) k hk rfl
  have hP_AK : P AK = (1 / 2 : ℝ≥0∞) ^ K.card := by
    rw [hAK_eq, hind.measure_inter_preimage_eq_mul S_fin
      (fun _ _ ↦ MeasurableSet.singleton _)]
    have hterm : ∀ p ∈ S_fin, P (coins p.1 p.2.1 p.2.2 ⁻¹' {b' p}) = (1 / 2 : ℝ≥0∞) :=
      fun p _ ↦ measure_coin_eq_half hmeas hfair p.1 p.2.1 p.2.2 (b' p)
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    have hinj : Function.Injective (fun k : Sym2 V × ℕ ↦ (r + 1, k.1, k.2)) := by
      intro k₁ k₂ h
      exact Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1
        (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
    rw [Finset.card_image_of_injective K hinj]
  rw [Measure.real_def, h_inter, hP_AK, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ← Measure.real_def]
  simp

private lemma setIntegral_prod_coin_succ {V Ω : Type*} [MeasurableSpace Ω]
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    (r : ℕ) (K : Finset (Sym2 V × ℕ)) (Φ : Sym2 V × ℕ → Bool → ℝ) {E : Set Ω}
    (hE : MeasurableSet[coinFiltration coins r] E) :
    ∫ ω in E, (∏ k ∈ K, Φ k (coins (r + 1) k.1 k.2 ω)) ∂P =
      P.real E * ∏ k ∈ K, ((1 / 2 : ℝ) * (Φ k true + Φ k false)) := by
  classical
  let atom (b : K → Bool) : Set Ω := E ∩ ⋂ k : K, {ω | coins (r + 1) k.1.1 k.1.2 ω = b k}
  have hE_m : MeasurableSet E := coinFiltration_le hmeas r _ hE
  have h_atom_m (b : K → Bool) : MeasurableSet (atom b) :=
    hE_m.inter (MeasurableSet.iInter fun k ↦
      (hmeas (r + 1) k.1.1 k.1.2) (MeasurableSet.singleton (b k)))
  have h_disj : Pairwise (Function.onFun Disjoint atom) := by
    intro b₁ b₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    obtain ⟨k, hk⟩ : ∃ k : K, b₁ k ≠ b₂ k := Function.ne_iff.mp hne
    have h1 := (Set.mem_iInter.mp h₁.2) k
    have h2 := (Set.mem_iInter.mp h₂.2) k
    exact hk (h1.symm.trans h2)
  have h_union : (⋃ b : K → Bool, atom b) = E := by
    ext ω
    simp only [Set.mem_iUnion, atom, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hω, _⟩ ↦ hω, fun hω ↦ ⟨fun k ↦ coins (r + 1) k.1.1 k.1.2 ω, hω, fun _ ↦ rfl⟩⟩
  have h_meas_F : Measurable (fun ω ↦ ∏ k ∈ K, Φ k (coins (r + 1) k.1 k.2 ω)) :=
    Finset.measurable_prod K fun k _ ↦ Measurable.of_discrete.comp (hmeas (r + 1) k.1 k.2)
  have h_int_F : Integrable (fun ω ↦ ∏ k ∈ K, Φ k (coins (r + 1) k.1 k.2 ω)) P := by
    refine Integrable.of_bound h_meas_F.aestronglyMeasurable
      (∏ k ∈ K, (|Φ k true| + |Φ k false|)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_
    cases coins (r + 1) k.1 k.2 ω <;> simp [abs_nonneg]
  conv_lhs => rw [← h_union]
  rw [integral_iUnion_fintype h_atom_m h_disj (fun _ ↦ h_int_F.integrableOn)]
  have h_term (b : K → Bool) :
      ∫ ω in atom b, (∏ k ∈ K, Φ k (coins (r + 1) k.1 k.2 ω)) ∂P =
        P.real E * ∏ k : K, ((1 / 2 : ℝ) * Φ k.1 (b k)) := by
    have h_eqOn : Set.EqOn (fun ω ↦ ∏ k ∈ K, Φ k (coins (r + 1) k.1 k.2 ω))
        (fun _ ↦ ∏ k : K, Φ k.1 (b k)) (atom b) := fun ω hω ↦ by
      dsimp only
      rw [← Finset.prod_coe_sort K]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk := (Set.mem_iInter.mp hω.2) k
      dsimp only [Set.mem_ofPred_eq] at hk
      rw [hk]
    rw [setIntegral_congr_fun (h_atom_m b) h_eqOn, setIntegral_const, smul_eq_mul,
      measureReal_coin_succ_finset_inter hmeas hfair hind r K b hE,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    ring
  simp_rw [h_term, ← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum fun (k : K) (c : Bool) ↦ (1 / 2 : ℝ) * Φ k.1 c,
    ← Finset.prod_coe_sort K (fun k ↦ (1 / 2 : ℝ) * (Φ k true + Φ k false))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_bool]
  ring

end CoinProductIntegral

section SingleRoundAndMain

private lemma hsRun_negAssoc_step {V T Ω : Type*} [Fintype V] [Fintype T] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀)
    {P : Measure Ω} [IsProbabilityMeasure P] (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    (r : ℕ) (B : Finset T) {g' : V → ℝ} (hg' : ∀ w, 0 ≤ g' w) {A' : Set Ω}
    (hA' : MeasurableSet[coinFiltration coins r] A') :
    ∫ ω in A', ∏ i ∈ B, g' ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ (r + 1)).loc i) ∂P ≤
      ∫ ω in A', ∏ i ∈ B, (∑ w : V, balancingMatrix (M (r + 1))
        ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ r).loc i) w * g' w) ∂P := by
  classical
  have : Finite {c : TokenConfig V T // IsValidConfig c} := finite_validConfig
  have : Fintype {c : TokenConfig V T // IsValidConfig c} := Fintype.ofFinite _
  let M' := M (r + 1)
  let hM' := hM (r + 1)
  let g_prev (u : V) : ℝ := ∑ w : V, balancingMatrix M' u w * g' w
  let E (c : {c : TokenConfig V T // IsValidConfig c}) : Set Ω :=
    A' ∩ {ω | hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ r = c.1}
  have hE_fil (c : {c : TokenConfig V T // IsValidConfig c}) :
      MeasurableSet[coinFiltration coins r] (E c) :=
    hA'.inter (measurableSet_coinFiltration_hsRun M hM coins cfg₀ r c.1)
  have hE_m (c : {c : TokenConfig V T // IsValidConfig c}) : MeasurableSet (E c) :=
    coinFiltration_le hmeas r _ (hE_fil c)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun c₁ c₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (Subtype.ext (h₁.2.symm.trans h₂.2))
  have hE_union : (⋃ c : {c : TokenConfig V T // IsValidConfig c}, E c) = A' := by
    ext ω
    simp only [Set.mem_iUnion, E, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hω, _⟩ ↦ hω, fun hω ↦ ?_⟩
    have hv := hsRun_preserves_isValidConfig M hM (fun s e h ↦ coins s e h ω) hvalid r
    exact ⟨⟨_, hv⟩, hω, rfl⟩
  have h_int_L : Integrable
      (fun ω ↦ ∏ i ∈ B, g' ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ (r + 1)).loc i)) P :=
    integrable_hsRun_comp M hM hmeas cfg₀ hvalid (r + 1) (fun c ↦ ∏ i ∈ B, g' (c.loc i))
  have h_int_R : Integrable
      (fun ω ↦ ∏ i ∈ B, g_prev ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ r).loc i)) P :=
    integrable_hsRun_comp M hM hmeas cfg₀ hvalid r (fun c ↦ ∏ i ∈ B, g_prev (c.loc i))
  rw [← hE_union, integral_iUnion_fintype hE_m hE_disj (fun _ ↦ h_int_L.integrableOn),
    integral_iUnion_fintype hE_m hE_disj (fun _ ↦ h_int_R.integrableOn)]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  let cfg := c.1
  let B_stay := B.filter fun i ↦ (hsMovePos M' hM' cfg i).1 ∉ M'.support
  let B_mov := B.filter fun i ↦ (hsMovePos M' hM' cfg i).1 ∈ M'.support
  let K := B_mov.image (hsKey M' hM' cfg)
  let Φ (k : Sym2 V × ℕ) (b : Bool) : ℝ :=
    ∏ i ∈ B_mov.filter (fun i ↦ hsKey M' hM' cfg i = k), hsTokenVal M' hM' cfg g' i b
  have hL_eq : Set.EqOn
      (fun ω ↦ ∏ i ∈ B, g' ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ (r + 1)).loc i))
      (fun ω ↦ (∏ i ∈ B_stay, g' (cfg.loc i)) *
        ∏ k ∈ K, Φ k (coins (r + 1) k.1 k.2 ω)) (E c) := fun ω hω ↦ by
    dsimp only
    have hrun : hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ r = cfg := hω.2
    rw [← Finset.prod_filter_mul_prod_filter_not B
        (fun i ↦ (hsMovePos M' hM' cfg i).1 ∉ M'.support)]
    simp only [not_not]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [hsRun_succ, hrun, (hsStep_stay_eq M' hM' _ cfg (Finset.mem_filter.mp hi).2).1]
    · rw [← Finset.prod_fiberwise_of_maps_to (s := B_mov) (t := K)
        (g := hsKey M' hM' cfg) (fun i hi ↦ Finset.mem_image_of_mem _ hi)]
      refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_mov := (Finset.mem_filter.mp hi).1
      have hi_k := (Finset.mem_filter.mp hi).2
      rw [hsRun_succ, hrun]
      exact hsStep_mov_eq_hsTokenVal M' hM' _ cfg g' (Finset.mem_filter.mp hi_mov).2 hi_k
  have hR_eq : Set.EqOn
      (fun ω ↦ ∏ i ∈ B, g_prev ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ r).loc i))
      (fun _ ↦ (∏ i ∈ B_stay, g' (cfg.loc i)) *
        ∏ k ∈ K, ∏ i ∈ B_mov.filter (fun i ↦ hsKey M' hM' cfg i = k), g_prev (cfg.loc i))
      (E c) := fun ω hω ↦ by
    dsimp only
    have hrun : hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ r = cfg := hω.2
    rw [hrun, ← Finset.prod_filter_mul_prod_filter_not B
        (fun i ↦ (hsMovePos M' hM' cfg i).1 ∉ M'.support)]
    simp only [not_not]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      exact sum_balancingMatrix_mul_of_not_mem
        (hsStep_stay_eq M' hM' (fun _ _ ↦ false) cfg (Finset.mem_filter.mp hi).2).2 g'
    · exact (Finset.prod_fiberwise_of_maps_to (s := B_mov) (t := K)
        (g := hsKey M' hM' cfg) (fun i hi ↦ Finset.mem_image_of_mem _ hi)
        (fun i ↦ g_prev (cfg.loc i))).symm
  rw [setIntegral_congr_fun (hE_m c) hL_eq, setIntegral_congr_fun (hE_m c) hR_eq,
    integral_const_mul, setIntegral_const, smul_eq_mul,
    setIntegral_prod_coin_succ hmeas hfair hind r K Φ (hE_fil c)]
  have h_stay_nn : 0 ≤ ∏ i ∈ B_stay, g' (cfg.loc i) :=
    Finset.prod_nonneg fun _ _ ↦ hg' _
  have h_prod_le :
      ∏ k ∈ K, ((1 / 2 : ℝ) * (Φ k true + Φ k false)) ≤
        ∏ k ∈ K, ∏ i ∈ B_mov.filter (fun i ↦ hsKey M' hM' cfg i = k), g_prev (cfg.loc i) := by
    refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) fun k hk ↦ ?_
    · exact mul_nonneg (by norm_num)
        (add_nonneg (Finset.prod_nonneg fun _ _ ↦ hsTokenVal_nonneg M' hM' cfg hg' _ true)
          (Finset.prod_nonneg fun _ _ ↦ hsTokenVal_nonneg M' hM' cfg hg' _ false))
    · obtain ⟨i₀, hi₀, hi₀_k⟩ := Finset.mem_image.mp hk
      exact hsKey_fiber_bound M' hM' c.2 g'
        ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hi₀_k⟩⟩
        (fun i hi ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
        (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_prod_le h_stay_nn)
    ENNReal.toReal_nonneg

private lemma hsRun_negAssoc_prod_le_aux {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀)
    {P : Measure Ω} [IsProbabilityMeasure P] (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    (B : Finset T) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) (k t₁ : ℕ) {A : Set Ω}
    (hA : MeasurableSet[coinFiltration coins t₁] A) :
    ∫ ω in A, ∏ i ∈ B, f ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ (t₁ + k)).loc i) ∂P ≤
      ∫ ω in A, ∏ i ∈ B,
        hsWeight M (t₁ + k) t₁ f ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc i) ∂P := by
  induction k generalizing t₁ with
  | zero =>
    simp only [Nat.add_zero]
    refine le_of_eq (setIntegral_congr_fun (coinFiltration_le hmeas t₁ _ hA) fun ω _ ↦ ?_)
    exact Finset.prod_congr rfl fun i _ ↦ (hsWeight_self M t₁ f _).symm
  | succ k ih =>
    have ih' := ih (t₁ + 1) (coinFiltration_mono coins (Nat.le_succ t₁) _ hA)
    rw [show t₁ + 1 + k = t₁ + (k + 1) by omega] at ih'
    have hstep := hsRun_negAssoc_step M hM coins cfg₀ hvalid hmeas hfair hind t₁ B
      (hsWeight_nonneg hM (t₁ + (k + 1)) (t₁ + 1) hf) hA
    refine ih'.trans (hstep.trans_eq ?_)
    refine setIntegral_congr_fun (coinFiltration_le hmeas t₁ _ hA) fun ω _ ↦ ?_
    exact Finset.prod_congr rfl fun i _ ↦
      (hsWeight_step M (by omega : t₁ < t₁ + (k + 1)) f _).symm

/-- Height-sensitive negative association, general nonnegative product
weight form across rounds `t₁ ≤ t₂` over any `coinFiltration coins t₁`-measurable event `A`. -/
theorem hsRun_negAssoc_prod_le {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀)
    {P : Measure Ω} [IsProbabilityMeasure P] (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (B : Finset T) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    {A : Set Ω} (hA : MeasurableSet[coinFiltration coins t₁] A) :
    ∫ ω in A, ∏ i ∈ B, f ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i) ∂P ≤
      ∫ ω in A, ∏ i ∈ B,
        (∑ v : V, matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂
          ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc i) v * f v) ∂P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hsRun_negAssoc_prod_le_aux M hM coins cfg₀ hvalid hmeas hfair hind B hf k t₁ hA

/-- Height-sensitive negative association, intersection event form
against any `coinFiltration coins t₁`-measurable conditioning set `A`. -/
theorem hsRun_negAssoc_inter {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀)
    {P : Measure Ω} [IsProbabilityMeasure P] (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (B : Finset T) (D : Finset V) {A : Set Ω}
    (hA : MeasurableSet[coinFiltration coins t₁] A) :
    P.real ((⋂ i ∈ B, {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∈ D}) ∩ A) ≤
      ∫ ω in A, ∏ i ∈ B,
        matrixEntrySetSum (matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂)
          ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc i) D ∂P := by
  classical
  let f : V → ℝ := fun v ↦ if v ∈ D then 1 else 0
  have hf : ∀ v, 0 ≤ f v := fun v ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hprod := hsRun_negAssoc_prod_le M hM coins cfg₀ hvalid hmeas hfair hind ht B f hf hA
  let S : Set Ω := ⋂ i ∈ B, {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∈ D}
  have hS : MeasurableSet S := coinFiltration_le hmeas t₂ _
    (by
      have heq : S = {ω | ∀ i ∈ B,
          (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∈ D} := by
        ext ω
        simp [S]
      rw [heq]
      exact measurableSet_coinFiltration_hsRun_pred M hM coins cfg₀ hvalid t₂
        (fun c ↦ ∀ i ∈ B, c.loc i ∈ D))
  have hL :
      (∫ ω in A, ∏ i ∈ B, f ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i) ∂P) =
        P.real (S ∩ A) := by
    have hfn : (fun ω ↦ ∏ i ∈ B, f ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i)) =
        S.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hω : ω ∈ S
      · have hi : ∀ i ∈ B, (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∈ D := by
          simpa [S] using hω
        rw [Set.indicator_of_mem hω]
        exact Finset.prod_eq_one fun i hiB ↦ by simp [f, hi i hiB]
      · have hex : ∃ i ∈ B, (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∉ D := by
          simpa [S] using hω
        obtain ⟨i, hiB, hiD⟩ := hex
        rw [Set.indicator_of_notMem hω]
        exact Finset.prod_eq_zero hiB (by simp [f, hiD])
    rw [hfn, setIntegral_indicator hS, setIntegral_one_eq_measureReal, Set.inter_comm]
  have hR :
      (∫ ω in A, ∏ i ∈ B,
          (∑ v : V, matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂
            ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc i) v * f v) ∂P) =
        ∫ ω in A, ∏ i ∈ B,
          matrixEntrySetSum (matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂)
            ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc i) D ∂P := by
    refine setIntegral_congr_fun (coinFiltration_le hmeas t₁ _ hA) fun ω _ ↦
      Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [f, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
      matrixEntrySetSum_def]
  rwa [hL, hR] at hprod

/-- Height-sensitive negative association conditioned on any
`coinFiltration coins t₁`-measurable event `A ⊆ {ω | (hsRun ... t₁).loc = w₁}` with positive
probability. -/
theorem hsRun_negAssoc_cond {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀)
    {P : Measure Ω} [IsProbabilityMeasure P] (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (w₁ : T → V) (B : Finset T) (D : Finset V) {A : Set Ω}
    (hA : MeasurableSet[coinFiltration coins t₁] A)
    (hAw : A ⊆ {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc = w₁})
    (hPA : P A ≠ 0) :
    (P[|A]).real (⋂ i ∈ B, {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∈ D}) ≤
        ∏ i ∈ B, (P[|A]).real
          {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∈ D} ∧
      (∏ i ∈ B, (P[|A]).real
          {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∈ D}) =
        ∏ i ∈ B, matrixEntrySetSum (matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂)
          (w₁ i) D := by
  have hAm : MeasurableSet A := coinFiltration_le hmeas t₁ _ hA
  have hPA_pos : 0 < P.real A :=
    ENNReal.toReal_pos hPA (measure_ne_top P A)
  have hPA_ne : P.real A ≠ 0 := hPA_pos.ne'
  have hcond_real (E : Set Ω) : (P[|A]).real E = P.real (E ∩ A) / P.real A := by
    rw [Measure.real_def, cond_apply hAm, ENNReal.toReal_mul, ENNReal.toReal_inv,
      Set.inter_comm A E, ← Measure.real_def, ← Measure.real_def, div_eq_inv_mul]
  have hsingle (i : T) :
      (P[|A]).real {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∈ D} =
        matrixEntrySetSum (matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂)
          (w₁ i) D := by
    rw [hcond_real]
    have h_eq : {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∈ D} ∩ A =
        ⋃ v ∈ D, {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i = v} ∩ A := by
      ext ω
      simp
    have h_disj : (↑D : Set V).PairwiseDisjoint fun v ↦
        {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i = v} ∩ A := by
      intro v₁ _ v₂ _ hne
      exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    have h_meas (v : V) (_ : v ∈ D) : MeasurableSet
        ({ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i = v} ∩ A) :=
      (coinFiltration_le hmeas t₂ _ (measurableSet_coinFiltration_hsRun_pred M hM coins cfg₀
        hvalid t₂ (fun c ↦ c.loc i = v))).inter hAm
    rw [h_eq, measureReal_biUnion_finset h_disj h_meas (fun _ _ ↦ measure_ne_top P _)]
    have hterm (v : V) :
        P.real ({ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i = v} ∩ A) =
          matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ (w₁ i) v * P.real A :=
      prob_hsRun_loc_eq_matrixProd M hM coins cfg₀ hmeas hfair hind ht (w₁ i) v i hA
        (fun ω hω ↦ congrFun (hAw hω) i)
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← matrixEntrySetSum_def]
    field_simp [hPA_ne]
  have hprod_eq :
      (∏ i ∈ B, (P[|A]).real
          {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∈ D}) =
        ∏ i ∈ B, matrixEntrySetSum (matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂)
          (w₁ i) D :=
    Finset.prod_congr rfl fun i _ ↦ hsingle i
  refine ⟨?_, hprod_eq⟩
  rw [hprod_eq, hcond_real, div_le_iff₀ hPA_pos, mul_comm]
  have hinter := hsRun_negAssoc_inter M hM coins cfg₀ hvalid hmeas hfair hind ht B D hA
  have hRHS :
      (∫ ω in A, ∏ i ∈ B,
          matrixEntrySetSum (matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂)
            ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc i) D ∂P) =
        P.real A *
          ∏ i ∈ B, matrixEntrySetSum (matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂)
            (w₁ i) D := by
    have heqOn : Set.EqOn
        (fun ω ↦ ∏ i ∈ B,
          matrixEntrySetSum (matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂)
            ((hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc i) D)
        (fun _ ↦ ∏ i ∈ B,
          matrixEntrySetSum (matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂)
            (w₁ i) D) A := fun ω hω ↦ by
      dsimp only
      have hloc : (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc = w₁ := hAw hω
      rw [hloc]
    rw [setIntegral_congr_fun hAm heqOn, setIntegral_const, smul_eq_mul]
  exact hinter.trans_eq hRHS

/-- Height-sensitive negative association conditioned on the round-`t₁`
token location vector `(hsRun ... t₁).loc = w₁`. -/
theorem hsRun_negAssoc_cond_loc {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀)
    {P : Measure Ω} [IsProbabilityMeasure P] (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (w₁ : T → V) (B : Finset T) (D : Finset V)
    (hpos : P {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc = w₁} ≠ 0) :
    (P[|{ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc = w₁}]).real
          (⋂ i ∈ B, {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∈ D}) ≤
        ∏ i ∈ B, (P[|{ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc = w₁}]).real
          {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∈ D} ∧
      (∏ i ∈ B, (P[|{ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc = w₁}]).real
          {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∈ D}) =
        ∏ i ∈ B, matrixEntrySetSum (matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂)
          (w₁ i) D :=
  hsRun_negAssoc_cond M hM coins cfg₀ hvalid hmeas hfair hind ht w₁ B D
    (measurableSet_coinFiltration_hsRun_pred M hM coins cfg₀ hvalid t₁ (fun c ↦ c.loc = w₁))
    (Set.Subset.refl _) hpos

/-- Height-sensitive negative association starting from round `0`. -/
theorem hsRun_negAssoc_zero {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀)
    {P : Measure Ω} [IsProbabilityMeasure P] (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    (t₂ : ℕ) (B : Finset T) (D : Finset V) :
    P.real (⋂ i ∈ B, {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∈ D}) ≤
        ∏ i ∈ B, P.real {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∈ D} ∧
      (∏ i ∈ B, P.real {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i ∈ D}) =
        ∏ i ∈ B, matrixEntrySetSum (matrixProd (fun s ↦ balancingMatrix (M s)) 1 t₂)
          (cfg₀.loc i) D := by
  simpa [cond_univ] using hsRun_negAssoc_cond M hM coins cfg₀ hvalid hmeas hfair hind
    (Nat.zero_le t₂) cfg₀.loc B D MeasurableSet.univ (fun _ _ ↦ by simp [hsRun_zero])
    (by simp)

end SingleRoundAndMain

end Papers.arxiv_2510_15473
