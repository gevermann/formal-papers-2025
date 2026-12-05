module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Takayuki Watanabe, "On the
   topology of the limit sets of non-autonomous iterated function systems", arXiv:2510.23255,
   https://arxiv.org/abs/2510.23255v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedCechHomology
public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedRelativeHomology
public import Papers.arxiv_2510_23255.Basic

/-!
# Čech–Sumi Homology and Cohomology Isomorphisms (`arXiv:2510.23255v2`, Section 3)

Čech–Sumi homology $\varprojlim_{k \ge 1} H_q(\mathcal{N}_{0, k}; G)$ and Čech–Sumi cohomology
$\varinjlim_{k \ge 1} H^q(\mathcal{N}_{0, k}; G)$ of a non-autonomous iterated function system on a
compact metric space, together with the isomorphisms to Wallace's finite-open-cover Čech homology
$\check{H}_q(J; G)$ and Čech cohomology $\check{H}^q(J; G)$ of the limit set $J$ for arbitrary
abelian coefficient groups $G$, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_23255.NonautonomousIFS.nerveProjIter`: multi-step simplicial nerve
  projection $\mathcal{N}_{j, b} \to \mathcal{N}_{j, a}$ (`j ≤ a ≤ b`).
- `Papers.arxiv_2510_23255.NonautonomousIFS.CechSumiHomology`,
  `Papers.arxiv_2510_23255.NonautonomousIFS.cechSumiHomologyStepEquiv`: Čech–Sumi homology
  $\varprojlim_{k \ge 1} H_q(\mathcal{N}_{0, k}; G)$ and sequential tower equivalence
  (`def:CechSumi`).
- `Papers.arxiv_2510_23255.NonautonomousIFS.CechSumiCohomology`: Čech–Sumi cohomology
  $\varinjlim_{k \ge 1} H^q(\mathcal{N}_{0, k}; G)$ (`rem:CohomCoeff`).
- `Papers.arxiv_2510_23255.NonautonomousIFS.cechSumiHomologyEquivCechHomology`,
  `Papers.arxiv_2510_23255.NonautonomousIFS.cechSumiHomologyIntEquivCechHomology`: isomorphism
  $\varprojlim_{k \ge 1} H_q(\mathcal{N}_{0, k}; G) \simeq_{\mathbb{Z}} \check{H}_q(J; G)$
  (`th:cechsumi`, `res:CechSumi`, `rem:CohomCoeff`).
- `Papers.arxiv_2510_23255.NonautonomousIFS.cechSumiCohomologyEquivCechCohomology`: dual
  isomorphism $\varinjlim_k H^q(\mathcal{N}_{0, k}; G) \simeq_{\mathbb{Z}} \check{H}^q(J; G)$
  (`rem:CohomCoeff`, `res:CechSumi`).

## Source correspondence

- `arXivVer2.tex` (`arXiv:2510.23255v2`):
  - `\label{res:CechSumi}` (Main Result B, `L280–286`).
  - Section 3, unnumbered cover-nerve definition (`L631–636`, paired with
    `PreAbstractSimplicialComplex.coverNerve`).
  - `\label{def:CechSumi}` (Definition 3.4, `L677–696`).
  - `\label{th:cechsumi}` (Theorem 3.6, `L776–808`).
  - `\label{rem:CohomCoeff}` (Remark 3.7, `L814–821`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_23255

open Filter Topology PreAbstractSimplicialComplex AlgebraicTopology TauCeti.Topology
  PaperLib.AlgebraicTopology

universe u v w

/-! ### 1. Multi-step nerve projections and Čech–Sumi (co)homology -/

section CechSumiDefs

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {I : ℕ → Type v} (Φ : NonautonomousIFS X I)

/-- Multi-step piece monotonicity $f_w(J_b) \subseteq f_{\mathrm{splitFst}\,w}(J_a)$ for
$j \le a \le b$. -/
theorem NonautonomousIFS.stagePiece_subset_splitFst {j a b : ℕ} (hja : j ≤ a) (hab : a ≤ b)
    (w : StageWord I j b) :
    Φ.stagePiece j b w ⊆ Φ.stagePiece j a (splitFst hja hab w) := by
  have hw := (xiVertex_splitFst_splitSnd hja hab w).symm
  conv_lhs => rw [hw, Φ.stagePiece_xiVertex hja hab]
  rw [Φ.stagePiece_def j a]
  exact Set.image_mono (Φ.stagePiece_subset_shiftedLimitSet hab _)

/-- Multi-step simplicial nerve projection $\mathcal{N}_{j, b} \to \mathcal{N}_{j, a}$ for
$j \le a \le b$. -/
def NonautonomousIFS.nerveProjIter [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]
    {j a b : ℕ} (hja : j ≤ a) (hab : a ≤ b) :
    SimplicialMap (Φ.nerveComplex j b).toPreAbstractSimplicialComplex
      (Φ.nerveComplex j a).toPreAbstractSimplicialComplex where
  toFun := splitFst hja hab
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      Φ.mem_nerveComplex_iff] at hσ ⊢
    rcases hσ with ⟨hσ_ne, x, hx⟩
    refine ⟨hσ_ne.image _, x, Set.mem_iInter₂.mpr fun u hu ↦ ?_⟩
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    exact Φ.stagePiece_subset_splitFst hja hab w (Set.mem_iInter₂.mp hx w hw)

@[simp] theorem NonautonomousIFS.nerveProjIter_apply [∀ r, Nonempty (I r)]
    [∀ r, DecidableEq (I r)] {j a b : ℕ} (hja : j ≤ a) (hab : a ≤ b) (w : StageWord I j b) :
    Φ.nerveProjIter hja hab w = splitFst hja hab w := by
  rfl

private lemma splitFst_comp_eq {j a b c : ℕ} (hja : j ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (w : StageWord I j c) :
    splitFst hja hab (splitFst (hja.trans hab) hbc w) = splitFst hja (hab.trans hbc) w := by
  let u₂ := splitFst (hja.trans hab) hbc w
  let v₂ := splitSnd (hja.trans hab) hbc w
  let u₁ := splitFst hja hab u₂
  let v₁ := splitSnd hja hab u₂
  have hw : w = xiVertex hja (hab.trans hbc) u₁ (xiVertex hab hbc v₁ v₂) := by
    have hu₂ : u₂ = xiVertex hja hab u₁ v₁ := (xiVertex_splitFst_splitSnd hja hab u₂).symm
    calc w = xiVertex (hja.trans hab) hbc u₂ v₂ := (xiVertex_splitFst_splitSnd _ _ w).symm
      _ = xiVertex (hja.trans hab) hbc (xiVertex hja hab u₁ v₁) v₂ := by rw [← hu₂]
      _ = xiVertex hja (hab.trans hbc) u₁ (xiVertex hab hbc v₁ v₂) :=
          xiVertex_assoc hja hab hbc _ _ _
  change u₁ = splitFst hja (hab.trans hbc) w
  rw [hw, splitFst_xiVertex]

private lemma splitFst_refl_eq [∀ r, Nonempty (I r)] {j a : ℕ} (hja : j ≤ a)
    (w : StageWord I j a) :
    splitFst hja (le_refl a) w = w := by
  obtain ⟨i₀⟩ := ‹∀ r, Nonempty (I r)› a
  let w' := xiVertex hja (Nat.le_succ a) w (stageWordSingle a i₀)
  have hc := splitFst_comp_eq (I := I) hja (le_refl a) (Nat.le_succ a) w'
  simpa only [w', splitFst_xiVertex] using hc

private lemma splitFst_succ_eq_phiVertex {j k : ℕ} (hjk : j ≤ k) (w : StageWord I j (k + 1)) :
    splitFst hjk (Nat.le_succ k) w = phiVertex hjk w := by
  conv_lhs => rw [← stageWordSnoc_phiVertex_lastCoord hjk w, stageWordSnoc_def, splitFst_xiVertex]

@[simp] theorem NonautonomousIFS.nerveProjIter_refl [∀ r, Nonempty (I r)]
    [∀ r, DecidableEq (I r)] {j a : ℕ} (hja : j ≤ a) :
    Φ.nerveProjIter hja (le_refl a) =
      SimplicialMap.id (Φ.nerveComplex j a).toPreAbstractSimplicialComplex :=
  DFunLike.ext _ _ fun w ↦ by
    rw [Φ.nerveProjIter_apply, SimplicialMap.id_apply]
    exact splitFst_refl_eq hja w

theorem NonautonomousIFS.nerveProjIter_comp [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]
    {j a b c : ℕ} (hja : j ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    (Φ.nerveProjIter hja hab).comp (Φ.nerveProjIter (hja.trans hab) hbc) =
      Φ.nerveProjIter hja (hab.trans hbc) :=
  DFunLike.ext _ _ fun w ↦ by
    rw [SimplicialMap.comp_apply, Φ.nerveProjIter_apply, Φ.nerveProjIter_apply,
      Φ.nerveProjIter_apply]
    exact splitFst_comp_eq hja hab hbc w

theorem NonautonomousIFS.nerveProjIter_succ [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]
    {j k : ℕ} (hjk : j ≤ k) :
    Φ.nerveProjIter hjk (Nat.le_succ k) = Φ.nerveProj hjk :=
  DFunLike.ext _ _ fun w ↦ by
    rw [Φ.nerveProjIter_apply, Φ.nerveProj_apply]
    exact splitFst_succ_eq_phiVertex hjk w

/-- Transition homomorphism $H_q(\mathcal{N}_{0, m_2 + 1}; G) \to H_q(\mathcal{N}_{0, m_1 + 1}; G)$
in the Čech–Sumi inverse system (`m : ℕ` indexes $k = m + 1 \ge 1$). -/
abbrev NonautonomousIFS.cechSumiHomologyTransition [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]
    (G : Type w) [AddCommGroup G] (q : ℕ) ⦃m₁ m₂ : ℕ⦄ (h : m₁ ≤ m₂) :
    (Φ.nerveComplex 0 (m₂ + 1)).toPreAbstractSimplicialComplex.OrientedHomology G q →ₗ[ℤ]
      (Φ.nerveComplex 0 (m₁ + 1)).toPreAbstractSimplicialComplex.OrientedHomology G q :=
  orientedHomologyMap (Φ.nerveProjIter (Nat.zero_le _) (Nat.succ_le_succ h)) G q

@[simp] theorem NonautonomousIFS.cechSumiHomologyTransition_id [∀ r, Nonempty (I r)]
    [∀ r, DecidableEq (I r)] (G : Type w) [AddCommGroup G] (q : ℕ) (m : ℕ) :
    Φ.cechSumiHomologyTransition G q (le_refl m) = LinearMap.id := by
  dsimp only [cechSumiHomologyTransition]
  rw [Φ.nerveProjIter_refl, orientedHomologyMap_id]

theorem NonautonomousIFS.cechSumiHomologyTransition_comp [∀ r, Nonempty (I r)]
    [∀ r, DecidableEq (I r)] (G : Type w) [AddCommGroup G] (q : ℕ)
    ⦃m₁ m₂ m₃ : ℕ⦄ (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) :
    (Φ.cechSumiHomologyTransition G q h₁₂).comp (Φ.cechSumiHomologyTransition G q h₂₃) =
      Φ.cechSumiHomologyTransition G q (h₁₂.trans h₂₃) := by
  dsimp only [cechSumiHomologyTransition]
  rw [← orientedHomologyMap_comp, Φ.nerveProjIter_comp]

/-- The $q$-th Čech–Sumi homology group $\varprojlim_{k \ge 1} H_q(\mathcal{N}_{0, k}; G)$ of `Φ`
with coefficients in `G` (`def:CechSumi`, `rem:CohomCoeff`). -/
abbrev NonautonomousIFS.CechSumiHomology [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]
    (G : Type w) [AddCommGroup G] (q : ℕ) : Type (max v w) :=
  InverseLimit (Φ.cechSumiHomologyTransition G q)

/-- Submodule of one-step compatible sequences in
$\prod_{m \ge 0} H_q(\mathcal{N}_{0, m+1}; G)$. -/
def NonautonomousIFS.CechSumiStepSubmodule [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    Submodule ℤ (∀ m : ℕ,
      (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.OrientedHomology G q) where
  carrier := {x | ∀ m : ℕ,
    orientedHomologyMap (Φ.nerveProj (Nat.zero_le (m + 1))) G q (x (m + 1)) = x m}
  zero_mem' m := map_zero _
  add_mem' hx hy m := by simp only [Pi.add_apply, map_add, hx m, hy m]
  smul_mem' n x hx m := by simp only [Pi.smul_apply, map_smul, hx m]

/-- Equivalence between `Φ.CechSumiHomology G q` and one-step compatible homology sequences along
$\phi_{0, k} : \mathcal{N}_{0, k+1} \to \mathcal{N}_{0, k}$ (`def:CechSumi`). -/
def NonautonomousIFS.cechSumiHomologyStepEquiv [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    Φ.CechSumiHomology G q ≃ₗ[ℤ] Φ.CechSumiStepSubmodule G q := by
  have hiff : ∀ x : ∀ m : ℕ,
      (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.OrientedHomology G q,
      x ∈ InverseLimit (Φ.cechSumiHomologyTransition G q) ↔ x ∈ Φ.CechSumiStepSubmodule G q := by
    intro x
    constructor
    · intro hx m
      have h1 := hx (Nat.le_succ m)
      dsimp only [cechSumiHomologyTransition] at h1
      rwa [Φ.nerveProjIter_succ] at h1
    · intro hstep m₁ m₂ h
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      induction d with
      | zero =>
        change Φ.cechSumiHomologyTransition G q (le_refl m₁) (x m₁) = x m₁
        rw [Φ.cechSumiHomologyTransition_id, LinearMap.id_apply]
      | succ d ih =>
        have hle1 : m₁ ≤ m₁ + d := Nat.le_add_right m₁ d
        have hle2 : m₁ + d ≤ m₁ + d + 1 := Nat.le_succ (m₁ + d)
        have hc := LinearMap.congr_fun (Φ.cechSumiHomologyTransition_comp G q hle1 hle2)
          (x (m₁ + d + 1))
        simp only [LinearMap.comp_apply] at hc
        have hs : Φ.cechSumiHomologyTransition G q hle2 (x (m₁ + d + 1)) = x (m₁ + d) := by
          dsimp only [cechSumiHomologyTransition]
          rw [Φ.nerveProjIter_succ]
          exact hstep (m₁ + d)
        calc Φ.cechSumiHomologyTransition G q h (x (m₁ + (d + 1)))
            = Φ.cechSumiHomologyTransition G q (hle1.trans hle2) (x (m₁ + d + 1)) := rfl
          _ = Φ.cechSumiHomologyTransition G q hle1
                (Φ.cechSumiHomologyTransition G q hle2 (x (m₁ + d + 1))) := hc.symm
          _ = Φ.cechSumiHomologyTransition G q hle1 (x (m₁ + d)) := by rw [hs]
          _ = x m₁ := ih hle1
  exact LinearEquiv.ofEq (InverseLimit (Φ.cechSumiHomologyTransition G q))
    (Φ.CechSumiStepSubmodule G q) (SetLike.ext hiff)

/-- Transition homomorphism $H^q(\mathcal{N}_{0, m_1 + 1}; G) \to H^q(\mathcal{N}_{0, m_2 + 1}; G)$
in the Čech–Sumi direct system (`rem:CohomCoeff`). -/
abbrev NonautonomousIFS.cechSumiCohomologyTransition [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]
    (G : Type w) [AddCommGroup G] (q : ℕ) (m₁ m₂ : ℕ) (h : m₁ ≤ m₂) :
    (Φ.nerveComplex 0 (m₁ + 1)).toPreAbstractSimplicialComplex.OrientedCohomology G q →ₗ[ℤ]
      (Φ.nerveComplex 0 (m₂ + 1)).toPreAbstractSimplicialComplex.OrientedCohomology G q :=
  orientedCohomologyMap (Φ.nerveProjIter (Nat.zero_le _) (Nat.succ_le_succ h)) G q

@[simp] theorem NonautonomousIFS.cechSumiCohomologyTransition_id [∀ r, Nonempty (I r)]
    [∀ r, DecidableEq (I r)] (G : Type w) [AddCommGroup G] (q : ℕ) (m : ℕ) :
    Φ.cechSumiCohomologyTransition G q m m (le_refl m) = LinearMap.id := by
  dsimp only [cechSumiCohomologyTransition]
  rw [Φ.nerveProjIter_refl, orientedCohomologyMap_id]

theorem NonautonomousIFS.cechSumiCohomologyTransition_comp [∀ r, Nonempty (I r)]
    [∀ r, DecidableEq (I r)] (G : Type w) [AddCommGroup G] (q : ℕ)
    (m₁ m₂ m₃ : ℕ) (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) :
    (Φ.cechSumiCohomologyTransition G q m₂ m₃ h₂₃).comp
        (Φ.cechSumiCohomologyTransition G q m₁ m₂ h₁₂) =
      Φ.cechSumiCohomologyTransition G q m₁ m₃ (h₁₂.trans h₂₃) := by
  dsimp only [cechSumiCohomologyTransition]
  rw [← orientedCohomologyMap_comp, Φ.nerveProjIter_comp]

/-- The $q$-th Čech–Sumi cohomology group $\varinjlim_{k \ge 1} H^q(\mathcal{N}_{0, k}; G)$ of `Φ`
with coefficients in `G` (`rem:CohomCoeff`, `res:CechSumi`). -/
abbrev NonautonomousIFS.CechSumiCohomology [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]
    (G : Type w) [AddCommGroup G] (q : ℕ) : Type (max v w) :=
  Module.DirectLimit
    (fun m : ℕ ↦ (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.OrientedCohomology G q)
    (Φ.cechSumiCohomologyTransition G q)

end CechSumiDefs

/-! ### 2. Open-thickening cofinal sequence and Theorem 3.6 (`th:cechsumi`, `res:CechSumi`) -/

section CechSumiIsomorphism

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {I : ℕ → Type v} (Φ : NonautonomousIFS X I)
variable [∀ r, Finite (I r)] [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]

omit [∀ r, DecidableEq (I r)] in
private lemma exists_nerve_preserving_radius (m : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      ∀ σ : Finset (StageWord I 0 (m + 1)),
        (σ.Nonempty ∧
          (⋂ v ∈ σ, (Subtype.val ⁻¹' Metric.thickening δ (Φ.stagePiece 0 (m + 1) v) :
            Set ↥Φ.limitSet)).Nonempty) ↔
          σ ∈ Φ.nerveComplex 0 (m + 1) := by
  let _ : Fintype (StageWord I 0 (m + 1)) := Fintype.ofFinite _
  have hsingle : ∀ σ : Finset (StageWord I 0 (m + 1)),
      σ.Nonempty → σ ∉ Φ.nerveComplex 0 (m + 1) →
      ∃ n : ℕ, ¬ (⋂ v ∈ σ,
        (Subtype.val ⁻¹' Metric.thickening (1 / ((n : ℝ) + 1)) (Φ.stagePiece 0 (m + 1) v) :
          Set ↥Φ.limitSet)).Nonempty := by
    intro σ hσ_ne hσ_not
    by_contra! hall
    have hseq : ∀ n : ℕ, ∃ x ∈ Φ.limitSet, ∀ v ∈ σ,
        x ∈ Metric.thickening (1 / ((n : ℝ) + 1)) (Φ.stagePiece 0 (m + 1) v) := by
      intro n
      obtain ⟨⟨x, hx⟩, hx_mem⟩ := hall n
      exact ⟨x, hx, fun v hv ↦ Set.mem_iInter₂.mp hx_mem v hv⟩
    choose x hx_lim hx_thick using hseq
    obtain ⟨x₀, hx₀_lim, φ, hφ_mono, hφ_tend⟩ := Φ.isCompact_limitSet.tendsto_subseq hx_lim
    have hx₀_all : ∀ v ∈ σ, x₀ ∈ Φ.stagePiece 0 (m + 1) v := by
      intro v hv
      have hdist : ∀ k : ℕ, ∃ y ∈ Φ.stagePiece 0 (m + 1) v,
          dist (x (φ k)) y < 1 / (((φ k : ℕ) : ℝ) + 1) := fun k ↦ by
        obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp (hx_thick (φ k) v hv)
        exact ⟨y, hy, hxy⟩
      choose y hy_piece hy_dist using hdist
      have hinv_tend : Tendsto (fun k : ℕ ↦ (1 / (((φ k : ℕ) : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      have hd0 : Tendsto (fun k : ℕ ↦ dist (y k) (x (φ k))) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ dist_nonneg)
          (fun k ↦ by rw [dist_comm]; exact (hy_dist k).le) hinv_tend
      have hy_tend : Tendsto y atTop (𝓝 x₀) := by
        rw [Metric.tendsto_atTop] at hφ_tend hd0 ⊢
        intro r hr
        obtain ⟨N₁, hN₁⟩ := hφ_tend (r / 2) (half_pos hr)
        obtain ⟨N₂, hN₂⟩ := hd0 (r / 2) (half_pos hr)
        refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
        have hd_k : dist (y k) (x (φ k)) < r / 2 := by
          simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN₂ k (le_of_max_le_right hk)
        calc dist (y k) x₀ ≤ dist (y k) (x (φ k)) + dist (x (φ k)) x₀ := dist_triangle _ _ _
          _ < r / 2 + r / 2 := add_lt_add hd_k (hN₁ k (le_of_max_le_left hk))
          _ = r := add_halves r
      exact (Φ.isClosed_stagePiece 0 (m + 1) v).mem_of_tendsto hy_tend
        (Eventually.of_forall hy_piece)
    exact hσ_not (Φ.mem_nerveComplex_iff.mpr ⟨hσ_ne, x₀, Set.mem_iInter₂.mpr hx₀_all⟩)
  classical
  let bad : Finset (Finset (StageWord I 0 (m + 1))) :=
    Finset.univ.filter fun σ ↦ σ.Nonempty ∧ σ ∉ Φ.nerveComplex 0 (m + 1)
  let idx (σ : Finset (StageWord I 0 (m + 1))) : ℕ :=
    if h : σ ∈ bad then Classical.choose (hsingle σ (Finset.mem_filter.mp h).2.1
      (Finset.mem_filter.mp h).2.2) else 0
  let N : ℕ := bad.sup idx
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun δ hδ_pos hδ_le σ ↦ ?_⟩
  rw [Φ.mem_nerveComplex_iff]
  constructor
  · rintro ⟨hσ_ne, z, hz⟩
    refine ⟨hσ_ne, ?_⟩
    by_contra hnot_mem
    have hbad : σ ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ_ne,
      fun hN_mem ↦ hnot_mem (Φ.mem_nerveComplex_iff.mp hN_mem).2⟩
    have hn_le : idx σ ≤ N := Finset.le_sup hbad
    have hrad_le : δ ≤ 1 / (((idx σ : ℕ) : ℝ) + 1) :=
      hδ_le.trans (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn_le 1))
    have hspec : ¬ (⋂ v ∈ σ,
        (Subtype.val ⁻¹' Metric.thickening (1 / (((idx σ : ℕ) : ℝ) + 1))
          (Φ.stagePiece 0 (m + 1) v) : Set ↥Φ.limitSet)).Nonempty := by
      dsimp only [idx]; simp only [hbad, ↓reduceDIte]
      exact Classical.choose_spec (hsingle σ (Finset.mem_filter.mp hbad).2.1
        (Finset.mem_filter.mp hbad).2.2)
    refine hspec ⟨z, Set.mem_iInter₂.mpr fun v hv ↦ ?_⟩
    exact Metric.thickening_mono hrad_le _ (Set.mem_iInter₂.mp hz v hv)
  · rintro ⟨⟨v₀, hv₀⟩, x, hx⟩
    have hx_lim : x ∈ Φ.limitSet := by
      rw [← Φ.shiftedLimitSet_zero]
      exact Φ.stagePiece_subset_shiftedLimitSet (Nat.zero_le _) v₀ (Set.mem_iInter₂.mp hx v₀ hv₀)
    refine ⟨⟨v₀, hv₀⟩, ⟨x, hx_lim⟩, Set.mem_iInter₂.mpr fun v hv ↦ ?_⟩
    exact Metric.self_subset_thickening hδ_pos _ (Set.mem_iInter₂.mp hx v hv)

private def stageWordEnumAux (m : ℕ) :
    ULift.{u} (Fin (Fintype.ofFinite (StageWord I 0 (m + 1))).card) ≃
      StageWord I 0 (m + 1) :=
  Equiv.ulift.trans (@Fintype.equivFin (StageWord I 0 (m + 1)) (Fintype.ofFinite _)).symm

private def stageThickeningCover (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    FiniteOpenCover ↥Φ.limitSet where
  n := (Fintype.ofFinite (StageWord I 0 (m + 1))).card
  opens i :=
    ⟨Subtype.val ⁻¹' Metric.thickening δ (Φ.stagePiece 0 (m + 1) (stageWordEnumAux m i)),
      Metric.isOpen_thickening.preimage continuous_subtype_val⟩
  isOpenCover := TopologicalSpace.IsOpenCover.of_sets
    (fun _ ↦ Metric.isOpen_thickening.preimage continuous_subtype_val) <| by
    ext ⟨x, hx⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx0 : x ∈ Φ.shiftedLimitSet 0 := by rwa [Φ.shiftedLimitSet_zero]
    rw [Φ.shiftedLimitSet_eq_iUnion_stagePiece (Nat.zero_le (m + 1))] at hx0
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx0
    refine ⟨(stageWordEnumAux m).symm v, ?_⟩
    change x ∈ Metric.thickening δ (Φ.stagePiece 0 (m + 1) (stageWordEnumAux m _))
    rw [(stageWordEnumAux m).apply_symm_apply]
    exact Metric.self_subset_thickening hδ _ hv

private abbrev stageWordEnum (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ULift.{u} (Fin (stageThickeningCover Φ m δ hδ).n) ≃ StageWord I 0 (m + 1) :=
  stageWordEnumAux m

omit [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] in
private lemma stageThickeningCover_opens (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (i : ULift.{u} (Fin (stageThickeningCover Φ m δ hδ).n)) :
    ((stageThickeningCover Φ m δ hδ).opens i : Set ↥Φ.limitSet) =
      Subtype.val ⁻¹' Metric.thickening δ
        (Φ.stagePiece 0 (m + 1) (stageWordEnum Φ m δ hδ i)) :=
  rfl

private def stageNerveSimplicialMap (m : ℕ) {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (hε : ∀ δ' : ℝ, 0 < δ' → δ' ≤ ε → ∀ σ : Finset (StageWord I 0 (m + 1)),
      (σ.Nonempty ∧
        (⋂ v ∈ σ, (Subtype.val ⁻¹' Metric.thickening δ' (Φ.stagePiece 0 (m + 1) v) :
          Set ↥Φ.limitSet)).Nonempty) ↔ σ ∈ Φ.nerveComplex 0 (m + 1)) :
    SimplicialMap (stageThickeningCover Φ m δ hδ).nerve
      (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex where
  toFun := stageWordEnum Φ m δ hδ
  map_face' τ hτ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, ← hε δ hδ hδε]
    rw [mem_coverNerve_iff] at hτ
    rcases hτ with ⟨hτ_ne, z, hz⟩
    refine ⟨hτ_ne.image _, z, Set.mem_iInter₂.mpr fun v hv ↦ ?_⟩
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    exact Set.mem_iInter₂.mp hz i hi

private def stageNerveInvSimplicialMap (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    SimplicialMap (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex
      (stageThickeningCover Φ m δ hδ).nerve where
  toFun := (stageWordEnum Φ m δ hδ).symm
  map_face' σ hσ := by
    let _ : DecidableEq (ULift.{u} (Fin (stageThickeningCover Φ m δ hδ).n)) := inferInstance
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      Φ.mem_nerveComplex_iff] at hσ
    rcases hσ with ⟨⟨v₀, hv₀⟩, x, hx⟩
    have hx_lim : x ∈ Φ.limitSet := by
      rw [← Φ.shiftedLimitSet_zero]
      exact Φ.stagePiece_subset_shiftedLimitSet (Nat.zero_le _) v₀ (Set.mem_iInter₂.mp hx v₀ hv₀)
    rw [mem_coverNerve_iff]
    refine ⟨Finset.Nonempty.image ⟨v₀, hv₀⟩ _, ⟨x, hx_lim⟩, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
    rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
    rw [stageThickeningCover_opens, (stageWordEnum Φ m δ hδ).apply_symm_apply]
    exact Metric.self_subset_thickening hδ _ (Set.mem_iInter₂.mp hx v hv)

private def stageNerveHomologyEquiv (m : ℕ) {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (hε : ∀ δ' : ℝ, 0 < δ' → δ' ≤ ε → ∀ σ : Finset (StageWord I 0 (m + 1)),
      (σ.Nonempty ∧
        (⋂ v ∈ σ, (Subtype.val ⁻¹' Metric.thickening δ' (Φ.stagePiece 0 (m + 1) v) :
          Set ↥Φ.limitSet)).Nonempty) ↔ σ ∈ Φ.nerveComplex 0 (m + 1))
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    (stageThickeningCover Φ m δ hδ).nerve.OrientedHomology G q ≃ₗ[ℤ]
      (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.OrientedHomology G q :=
  LinearEquiv.ofLinearMap
    (orientedHomologyMap (stageNerveSimplicialMap Φ m hδ hδε hε) G q)
    (orientedHomologyMap (stageNerveInvSimplicialMap Φ m δ hδ) G q)
    (by
      rw [← orientedHomologyMap_comp]
      have hcomp : (stageNerveSimplicialMap Φ m hδ hδε hε).comp
          (stageNerveInvSimplicialMap Φ m δ hδ) = SimplicialMap.id _ :=
        DFunLike.ext _ _ fun v ↦ by
          simp [SimplicialMap.comp_apply, SimplicialMap.id_apply,
            stageNerveSimplicialMap, stageNerveInvSimplicialMap]
      rw [hcomp, orientedHomologyMap_id])
    (by
      rw [← orientedHomologyMap_comp]
      have hcomp : (stageNerveInvSimplicialMap Φ m δ hδ).comp
          (stageNerveSimplicialMap Φ m hδ hδε hε) = SimplicialMap.id _ :=
        DFunLike.ext _ _ fun i ↦ by
          simp [SimplicialMap.comp_apply, SimplicialMap.id_apply,
            stageNerveSimplicialMap, stageNerveInvSimplicialMap]
      rw [hcomp, orientedHomologyMap_id])

private def stageNerveCohomologyEquiv (m : ℕ) {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (hε : ∀ δ' : ℝ, 0 < δ' → δ' ≤ ε → ∀ σ : Finset (StageWord I 0 (m + 1)),
      (σ.Nonempty ∧
        (⋂ v ∈ σ, (Subtype.val ⁻¹' Metric.thickening δ' (Φ.stagePiece 0 (m + 1) v) :
          Set ↥Φ.limitSet)).Nonempty) ↔ σ ∈ Φ.nerveComplex 0 (m + 1))
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.OrientedCohomology G q ≃ₗ[ℤ]
      (stageThickeningCover Φ m δ hδ).nerve.OrientedCohomology G q :=
  LinearEquiv.ofLinearMap
    (orientedCohomologyMap (stageNerveSimplicialMap Φ m hδ hδε hε) G q)
    (orientedCohomologyMap (stageNerveInvSimplicialMap Φ m δ hδ) G q)
    (by
      rw [← orientedCohomologyMap_comp]
      have hcomp : (stageNerveInvSimplicialMap Φ m δ hδ).comp
          (stageNerveSimplicialMap Φ m hδ hδε hε) = SimplicialMap.id _ :=
        DFunLike.ext _ _ fun i ↦ by
          simp [SimplicialMap.comp_apply, SimplicialMap.id_apply,
            stageNerveSimplicialMap, stageNerveInvSimplicialMap]
      rw [hcomp, orientedCohomologyMap_id])
    (by
      rw [← orientedCohomologyMap_comp]
      have hcomp : (stageNerveSimplicialMap Φ m hδ hδε hε).comp
          (stageNerveInvSimplicialMap Φ m δ hδ) = SimplicialMap.id _ :=
        DFunLike.ext _ _ fun v ↦ by
          simp [SimplicialMap.comp_apply, SimplicialMap.id_apply,
            stageNerveSimplicialMap, stageNerveInvSimplicialMap]
      rw [hcomp, orientedCohomologyMap_id])

private def cofinalRadiusSeq (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => min (ε 0) 1
  | m + 1 => min (min (ε (m + 1)) (1 / ((m : ℝ) + 2))) (cofinalRadiusSeq ε m / 2)

private lemma cofinalRadiusSeq_pos {ε : ℕ → ℝ} (hε : ∀ m, 0 < ε m) :
    ∀ m : ℕ, 0 < cofinalRadiusSeq ε m
  | 0 => lt_min (hε 0) zero_lt_one
  | m + 1 => lt_min (lt_min (hε (m + 1)) (by positivity))
      (half_pos (cofinalRadiusSeq_pos hε m))

private lemma cofinalRadiusSeq_le_eps {ε : ℕ → ℝ} : ∀ m : ℕ, cofinalRadiusSeq ε m ≤ ε m
  | 0 => min_le_left _ _
  | _ + 1 => (min_le_left _ _).trans (min_le_left _ _)

private lemma cofinalRadiusSeq_le_inv {ε : ℕ → ℝ} :
    ∀ m : ℕ, cofinalRadiusSeq ε m ≤ 1 / ((m : ℝ) + 1)
  | 0 => by
    dsimp only [cofinalRadiusSeq]
    norm_num
  | m + 1 => by
    dsimp only [cofinalRadiusSeq]
    have hcast : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    exact (min_le_left _ _).trans (min_le_right _ _)

private lemma cofinalRadiusSeq_antitone {ε : ℕ → ℝ} (hε : ∀ m, 0 < ε m) :
    Antitone (cofinalRadiusSeq ε) :=
  antitone_nat_of_succ_le fun m ↦
    (min_le_right _ _).trans (half_le_self (cofinalRadiusSeq_pos hε m).le)

omit [∀ r, Finite (I r)] [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] in
private lemma stagePiece_subset_splitFst {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (w : StageWord I j ℓ) :
    Φ.stagePiece j ℓ w ⊆ Φ.stagePiece j k (splitFst hjk hkℓ w) := by
  conv_lhs => rw [← xiVertex_splitFst_splitSnd hjk hkℓ w]
  rw [Φ.stagePiece_xiVertex hjk hkℓ, Φ.stagePiece_def j k]
  exact Set.image_mono (Φ.stagePiece_subset_shiftedLimitSet hkℓ _)

/-- **Theorem 3.6 & Main Result B (`th:cechsumi`, `res:CechSumi`, `rem:CohomCoeff`)**: for any
abelian group `G` and degree `q : ℕ`, the Čech–Sumi homology group
`Φ.CechSumiHomology G q` is canonically isomorphic to the Čech homology group
`AlgebraicTopology.CechHomology ↥Φ.limitSet G q` of the limit set `Φ.limitSet`. -/
def NonautonomousIFS.cechSumiHomologyEquivCechHomology (G : Type w) [AddCommGroup G] (q : ℕ) :
    Φ.CechSumiHomology G q ≃ₗ[ℤ] CechHomology ↥Φ.limitSet G q := by
  have hex := exists_nerve_preserving_radius Φ
  choose ε hε_pos hε_nerve using hex
  let δ := cofinalRadiusSeq ε
  have hδ_pos : ∀ m, 0 < δ m := cofinalRadiusSeq_pos hε_pos
  have hδ_eps : ∀ m, δ m ≤ ε m := cofinalRadiusSeq_le_eps
  have hδ_anti : Antitone δ := cofinalRadiusSeq_antitone hε_pos
  let c : ℕ → FiniteOpenCover ↥Φ.limitSet := fun m ↦ stageThickeningCover Φ m (δ m) (hδ_pos m)
  have href_map : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
      (j : ULift.{u} (Fin (c m₂).n)),
      ((c m₂).opens j : Set ↥Φ.limitSet) ⊆
        ((c m₁).opens ((stageWordEnum Φ m₁ (δ m₁) (hδ_pos m₁)).symm
          (splitFst (Nat.zero_le _) (Nat.succ_le_succ h)
            (stageWordEnum Φ m₂ (δ m₂) (hδ_pos m₂) j))) : Set ↥Φ.limitSet) := by
    intro m₁ m₂ h j
    rw [stageThickeningCover_opens, stageThickeningCover_opens,
      (stageWordEnum Φ m₁ (δ m₁) (hδ_pos m₁)).apply_symm_apply]
    refine Set.preimage_mono fun y hy ↦ ?_
    obtain ⟨z, hz_piece, hyz⟩ :=
      Metric.mem_thickening_iff.mp (Metric.thickening_mono (hδ_anti h) _ hy)
    exact Metric.mem_thickening_iff.mpr
      ⟨z, stagePiece_subset_splitFst Φ (Nat.zero_le _) (Nat.succ_le_succ h) _ hz_piece, hyz⟩
  have hc_mono : Monotone c := fun m₁ m₂ h ↦
    (FiniteOpenCover.le_iff_isCoverRefinement _ _).mpr fun j ↦ ⟨_, href_map h j⟩
  have hc_cofinal : ∀ U : FiniteOpenCover ↥Φ.limitSet, ∃ m : ℕ, U ≤ c m := by
    intro U
    have _ : CompactSpace ↥Φ.limitSet := isCompact_iff_compactSpace.mp Φ.isCompact_limitSet
    have hcov : (⋃ i : ULift.{u} (Fin U.n), (U.opens i : Set ↥Φ.limitSet)) = Set.univ := by
      ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hz : z ∈ (⊤ : TopologicalSpace.Opens ↥Φ.limitSet) := trivial
      rwa [← U.isOpenCover.iSup_eq_top, TopologicalSpace.Opens.mem_iSup] at hz
    obtain ⟨η, hη_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
      (fun i : ULift.{u} (Fin U.n) ↦ (U.opens i).isOpen) (by rw [hcov])
    have htend : Tendsto (fun m : ℕ ↦
        (1 / ((m : ℝ) + 1)) +
          (Φ.contractionFactor : ℝ) ^ (m + 1) * Metric.diam (Set.univ : Set X))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun m : ℕ ↦
          (Φ.contractionFactor : ℝ) ^ (m + 1) * Metric.diam (Set.univ : Set X)) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _)
          (NNReal.coe_lt_one.mpr Φ.contractionFactor_lt_one)).comp
          (tendsto_add_atTop_nat 1)).mul_const _
      simpa using h1.add h2
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hη_pos)).exists
    refine ⟨m, (FiniteOpenCover.le_iff_isCoverRefinement U (c m)).mpr fun j ↦ ?_⟩
    let v := stageWordEnum Φ m (δ m) (hδ_pos m) j
    obtain ⟨x₀, hx₀_piece⟩ := Φ.stagePiece_nonempty 0 (m + 1) v
    have hx₀_lim : x₀ ∈ Φ.limitSet := by
      rw [← Φ.shiftedLimitSet_zero]
      exact Φ.stagePiece_subset_shiftedLimitSet (Nat.zero_le _) v hx₀_piece
    obtain ⟨i, hi_ball⟩ := hleb ⟨x₀, hx₀_lim⟩ (Set.mem_univ _)
    refine ⟨i, fun z hz ↦ hi_ball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq]
    obtain ⟨y, hy_piece, hzy⟩ := Metric.mem_thickening_iff.mp hz
    have hdiam_v : Metric.diam (Φ.stagePiece 0 (m + 1) v) ≤
        (Φ.contractionFactor : ℝ) ^ (m + 1) * Metric.diam (Set.univ : Set X) := by
      have hd := Φ.diam_stagePiece_le_univ 0 (m + 1) v
      rw [Nat.sub_zero] at hd
      exact hd
    have hyx₀ : dist y x₀ ≤ (Φ.contractionFactor : ℝ) ^ (m + 1) * Metric.diam (Set.univ : Set X) :=
      (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) hy_piece hx₀_piece).trans hdiam_v
    calc dist z.1 x₀ ≤ dist z.1 y + dist y x₀ := dist_triangle _ _ _
      _ < δ m + (Φ.contractionFactor : ℝ) ^ (m + 1) * Metric.diam (Set.univ : Set X) :=
          add_lt_add_of_lt_of_le hzy hyx₀
      _ ≤ (1 / ((m : ℝ) + 1)) +
            (Φ.contractionFactor : ℝ) ^ (m + 1) * Metric.diam (Set.univ : Set X) :=
          add_le_add_left (cofinalRadiusSeq_le_inv m) _
      _ < η := hm
  let eStage (m : ℕ) := stageNerveHomologyEquiv Φ m (hδ_pos m) (hδ_eps m) (hε_nerve m) G q
  have he_comm : ∀ ⦃m₁ m₂ : ℕ⦄ (h : m₁ ≤ m₂),
      (eStage m₁ : _ →ₗ[ℤ] _).comp (cechHomologyTransition G q (hc_mono h)) =
        (Φ.cechSumiHomologyTransition G q h).comp (eStage m₂ : _ →ₗ[ℤ] _) := by
    intro m₁ m₂ h
    let href := (FiniteOpenCover.le_iff_isCoverRefinement (c m₁) (c m₂)).mp (hc_mono h)
    let φ := fun j ↦ (stageWordEnum Φ m₁ (δ m₁) (hδ_pos m₁)).symm
      (splitFst (Nat.zero_le _) (Nat.succ_le_succ h)
        (stageWordEnum Φ m₂ (δ m₂) (hδ_pos m₂) j))
    change (orientedHomologyMap (stageNerveSimplicialMap Φ m₁ (hδ_pos m₁) (hδ_eps m₁)
        (hε_nerve m₁)) G q).comp (coverRefinementHomologyMap href G q) =
      (orientedHomologyMap (Φ.nerveProjIter (Nat.zero_le _) (Nat.succ_le_succ h)) G q).comp
        (orientedHomologyMap (stageNerveSimplicialMap Φ m₂ (hδ_pos m₂) (hδ_eps m₂)
          (hε_nerve m₂)) G q)
    rw [coverRefinementHomologyMap_eq href φ (href_map h), ← orientedHomologyMap_comp,
      ← orientedHomologyMap_comp]
    congr 1
    refine DFunLike.ext _ _ fun j ↦ ?_
    rw [SimplicialMap.comp_apply, SimplicialMap.comp_apply, coverNerveMap_apply]
    dsimp only [stageNerveSimplicialMap, φ]
    rw [Φ.nerveProjIter_apply]
    exact (stageWordEnum Φ m₁ (δ m₁) (hδ_pos m₁)).apply_symm_apply _
  exact (InverseLimit.equivOfEquiv eStage he_comm).symm.trans
    (cechHomologyCofinalEquiv hc_mono hc_cofinal G q).symm

/-- Integral specialization $\varprojlim_{k \ge 1} H_q(\mathcal{N}_{0, k}; \mathbb{Z})
\simeq_{\mathbb{Z}} \check{H}_q(J; \mathbb{Z})$ (`th:cechsumi`). -/
def NonautonomousIFS.cechSumiHomologyIntEquivCechHomology (q : ℕ) :
    Φ.CechSumiHomology ℤ q ≃ₗ[ℤ] CechHomology ↥Φ.limitSet ℤ q :=
  Φ.cechSumiHomologyEquivCechHomology ℤ q

/-- **Remark 3.7 & Main Result B (`rem:CohomCoeff`, `res:CechSumi`)**: for any abelian group `G`
and degree `q : ℕ`, the Čech–Sumi cohomology group `Φ.CechSumiCohomology G q` is canonically
isomorphic to the Čech cohomology group `AlgebraicTopology.CechCohomology ↥Φ.limitSet G q`. -/
def NonautonomousIFS.cechSumiCohomologyEquivCechCohomology (G : Type w) [AddCommGroup G] (q : ℕ) :
    Φ.CechSumiCohomology G q ≃ₗ[ℤ] CechCohomology ↥Φ.limitSet G q := by
  have hex := exists_nerve_preserving_radius Φ
  choose ε hε_pos hε_nerve using hex
  let δ := cofinalRadiusSeq ε
  have hδ_pos : ∀ m, 0 < δ m := cofinalRadiusSeq_pos hε_pos
  have hδ_eps : ∀ m, δ m ≤ ε m := cofinalRadiusSeq_le_eps
  have hδ_anti : Antitone δ := cofinalRadiusSeq_antitone hε_pos
  let c : ℕ → FiniteOpenCover ↥Φ.limitSet := fun m ↦ stageThickeningCover Φ m (δ m) (hδ_pos m)
  have href_map : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
      (j : ULift.{u} (Fin (c m₂).n)),
      ((c m₂).opens j : Set ↥Φ.limitSet) ⊆
        ((c m₁).opens ((stageWordEnum Φ m₁ (δ m₁) (hδ_pos m₁)).symm
          (splitFst (Nat.zero_le _) (Nat.succ_le_succ h)
            (stageWordEnum Φ m₂ (δ m₂) (hδ_pos m₂) j))) : Set ↥Φ.limitSet) := by
    intro m₁ m₂ h j
    rw [stageThickeningCover_opens, stageThickeningCover_opens,
      (stageWordEnum Φ m₁ (δ m₁) (hδ_pos m₁)).apply_symm_apply]
    refine Set.preimage_mono fun y hy ↦ ?_
    obtain ⟨z, hz_piece, hyz⟩ :=
      Metric.mem_thickening_iff.mp (Metric.thickening_mono (hδ_anti h) _ hy)
    exact Metric.mem_thickening_iff.mpr
      ⟨z, stagePiece_subset_splitFst Φ (Nat.zero_le _) (Nat.succ_le_succ h) _ hz_piece, hyz⟩
  have hc_mono : Monotone c := fun m₁ m₂ h ↦
    (FiniteOpenCover.le_iff_isCoverRefinement _ _).mpr fun j ↦ ⟨_, href_map h j⟩
  have hc_cofinal : ∀ U : FiniteOpenCover ↥Φ.limitSet, ∃ m : ℕ, U ≤ c m := by
    intro U
    have _ : CompactSpace ↥Φ.limitSet := isCompact_iff_compactSpace.mp Φ.isCompact_limitSet
    have hcov : (⋃ i : ULift.{u} (Fin U.n), (U.opens i : Set ↥Φ.limitSet)) = Set.univ := by
      ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hz : z ∈ (⊤ : TopologicalSpace.Opens ↥Φ.limitSet) := trivial
      rwa [← U.isOpenCover.iSup_eq_top, TopologicalSpace.Opens.mem_iSup] at hz
    obtain ⟨η, hη_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
      (fun i : ULift.{u} (Fin U.n) ↦ (U.opens i).isOpen) (by rw [hcov])
    have htend : Tendsto (fun m : ℕ ↦
        (1 / ((m : ℝ) + 1)) +
          (Φ.contractionFactor : ℝ) ^ (m + 1) * Metric.diam (Set.univ : Set X))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun m : ℕ ↦
          (Φ.contractionFactor : ℝ) ^ (m + 1) * Metric.diam (Set.univ : Set X)) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _)
          (NNReal.coe_lt_one.mpr Φ.contractionFactor_lt_one)).comp
          (tendsto_add_atTop_nat 1)).mul_const _
      simpa using h1.add h2
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hη_pos)).exists
    refine ⟨m, (FiniteOpenCover.le_iff_isCoverRefinement U (c m)).mpr fun j ↦ ?_⟩
    let v := stageWordEnum Φ m (δ m) (hδ_pos m) j
    obtain ⟨x₀, hx₀_piece⟩ := Φ.stagePiece_nonempty 0 (m + 1) v
    have hx₀_lim : x₀ ∈ Φ.limitSet := by
      rw [← Φ.shiftedLimitSet_zero]
      exact Φ.stagePiece_subset_shiftedLimitSet (Nat.zero_le _) v hx₀_piece
    obtain ⟨i, hi_ball⟩ := hleb ⟨x₀, hx₀_lim⟩ (Set.mem_univ _)
    refine ⟨i, fun z hz ↦ hi_ball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq]
    obtain ⟨y, hy_piece, hzy⟩ := Metric.mem_thickening_iff.mp hz
    have hdiam_v : Metric.diam (Φ.stagePiece 0 (m + 1) v) ≤
        (Φ.contractionFactor : ℝ) ^ (m + 1) * Metric.diam (Set.univ : Set X) := by
      have hd := Φ.diam_stagePiece_le_univ 0 (m + 1) v
      rw [Nat.sub_zero] at hd
      exact hd
    have hyx₀ : dist y x₀ ≤ (Φ.contractionFactor : ℝ) ^ (m + 1) * Metric.diam (Set.univ : Set X) :=
      (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) hy_piece hx₀_piece).trans hdiam_v
    calc dist z.1 x₀ ≤ dist z.1 y + dist y x₀ := dist_triangle _ _ _
      _ < δ m + (Φ.contractionFactor : ℝ) ^ (m + 1) * Metric.diam (Set.univ : Set X) :=
          add_lt_add_of_lt_of_le hzy hyx₀
      _ ≤ (1 / ((m : ℝ) + 1)) +
            (Φ.contractionFactor : ℝ) ^ (m + 1) * Metric.diam (Set.univ : Set X) :=
          add_le_add_left (cofinalRadiusSeq_le_inv m) _
      _ < η := hm
  let eStage (m : ℕ) := stageNerveCohomologyEquiv Φ m (hδ_pos m) (hδ_eps m) (hε_nerve m) G q
  have he_comm : ∀ (m₁ m₂ : ℕ) (h : m₁ ≤ m₂),
      (eStage m₂ : _ →ₗ[ℤ] _).comp (Φ.cechSumiCohomologyTransition G q m₁ m₂ h) =
        (cechCohomologyTransition G q (c m₁) (c m₂) (hc_mono h)).comp
          (eStage m₁ : _ →ₗ[ℤ] _) := by
    intro m₁ m₂ h
    let href := (FiniteOpenCover.le_iff_isCoverRefinement (c m₁) (c m₂)).mp (hc_mono h)
    let φ := fun j ↦ (stageWordEnum Φ m₁ (δ m₁) (hδ_pos m₁)).symm
      (splitFst (Nat.zero_le _) (Nat.succ_le_succ h)
        (stageWordEnum Φ m₂ (δ m₂) (hδ_pos m₂) j))
    change (orientedCohomologyMap (stageNerveSimplicialMap Φ m₂ (hδ_pos m₂) (hδ_eps m₂)
        (hε_nerve m₂)) G q).comp
        (orientedCohomologyMap (Φ.nerveProjIter (Nat.zero_le _) (Nat.succ_le_succ h)) G q) =
      (coverRefinementCohomologyMap href G q).comp
        (orientedCohomologyMap (stageNerveSimplicialMap Φ m₁ (hδ_pos m₁) (hδ_eps m₁)
          (hε_nerve m₁)) G q)
    rw [coverRefinementCohomologyMap_eq href φ (href_map h), ← orientedCohomologyMap_comp,
      ← orientedCohomologyMap_comp]
    congr 1
    refine DFunLike.ext _ _ fun j ↦ ?_
    rw [SimplicialMap.comp_apply, SimplicialMap.comp_apply, coverNerveMap_apply]
    dsimp only [stageNerveSimplicialMap, φ]
    rw [Φ.nerveProjIter_apply]
    exact ((stageWordEnum Φ m₁ (δ m₁) (hδ_pos m₁)).apply_symm_apply _).symm
  exact (Module.DirectLimit.congr eStage he_comm).trans
    (cechCohomologyCofinalEquiv hc_mono hc_cofinal G q)

end CechSumiIsomorphism

end Papers.arxiv_2510_23255
