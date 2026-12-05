module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sejal Babel, Martha Łącka,
   Marcel Mroczek, "Generic Points in a Characteristic Class for Amenable Group Actions
   Are Closed in the Besicovitch Pseudometric", arXiv:2510.26572,
   https://arxiv.org/abs/2510.26572. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26572.PeriodicOrbit
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Section 5 Applications: Residually Finite Groups and Visible Lattice Points

Formalization of Section 5 of `arXiv:2510.26572v1` (Babel, Łącka, Mroczek):

- **Example 5.1 (Residually finite amenable group bit-flip configurations)**:
  `CortezPetiteFolnerData`, `bitFlipSeq`, and `example_residuallyFinite_bitFlip_generic`.
- **Example 5.2 (`\label{visible}`) & Figure 1 (`\label{fig:coprime_lattice_view}`) (Visible lattice
  points in $\mathbb{Z}^2$)**: `visibleLatticePoints`,
  `mem_visibleLatticePoints_iff_not_prime_dvd`, `squareFolnerZ2`, `isLeftFolnerSeq_squareFolnerZ2`,
  `visibleConfig`, `visibleApproxConfig`, `tendsto_dbarSeqDist_visibleApproxConfig`, and
  `example_visibleLatticePoints_generic`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2510_26572

private lemma upperAsympDensityF_eq_limsup_filter_ex {G : Type*} (F : ℕ → Finset G)
    (P : G → Prop) [DecidablePred P] :
    upperAsympDensityF F {g | P g} =
      Filter.limsup (fun n ↦ (((F n).filter P).card : ℝ) / ((F n).card : ℝ)) atTop := by
  rw [upperAsympDensityF_def]
  congr 1 with n
  have heq : {g | P g} ∩ (F n : Set G) = (((F n).filter P : Finset G) : Set G) := by
    ext g; simp [and_comm]
  rw [heq, Set.ncard_coe_finset]

/-! ### 1. Example 5.1: Residually Finite Amenable Group Bit-Flip Configurations -/

section ExampleResiduallyFinite

/-- Cortez–Petite Følner tiling data for a countable residually finite amenable group `G`
(Example 5.1 of `arXiv:2510.26572v1`, citing Cortez–Petite Lemma 4): a descending sequence `(H_n)`
of finite-index normal subgroups with trivial intersection and a left Følner sequence `(F_n)`
such that each `F_n` is a fundamental domain for `G / H_n` and `F_{n+1}` tiles into translates
`F_n * v` over `v ∈ F_{n+1} ∩ H_n`. -/
structure CortezPetiteFolnerData (G : Type*) [Group G] [DecidableEq G] where
  /-- Descending sequence of finite-index normal subgroups. -/
  H : ℕ → Subgroup G
  h_normal : ∀ n : ℕ, (H n).Normal
  h_fin : ∀ n : ℕ, (H n).FiniteIndex
  h_anti : Antitone H
  h_cap : (⨅ n : ℕ, (H n : Set G)) = {1}
  /-- Left Følner sequence of fundamental domains. -/
  F : ℕ → Finset G
  hF : IsLeftFolnerSeq F
  /-- `(i)` `F n` is a fundamental domain for `G / H n`. -/
  h_fund : ∀ (n : ℕ) (q : G ⧸ H n), ∃! f ∈ F n, QuotientGroup.mk f = q
  /-- `(ii)` Nested tiling `F (n + 1) = ⨆_{v ∈ F (n + 1) ∩ H n} F n * v`. -/
  h_tiling : ∀ (n : ℕ) (g : G),
    g ∈ F (n + 1) ↔ ∃ f ∈ F n, ∃ v ∈ F (n + 1), v ∈ H n ∧ f * v = g
  h_tiling_unique : ∀ (n : ℕ) (f₁ f₂ v₁ v₂ : G),
    f₁ ∈ F n → f₂ ∈ F n → v₁ ∈ F (n + 1) → v₁ ∈ H n → v₂ ∈ F (n + 1) → v₂ ∈ H n →
    f₁ * v₁ = f₂ * v₂ → f₁ = f₂ ∧ v₁ = v₂

/-- The unique representative in `cp.F n` of the coset `g * cp.H n`. -/
noncomputable def CortezPetiteFolnerData.fundRep {G : Type*} [Group G] [DecidableEq G]
    (cp : CortezPetiteFolnerData G) (n : ℕ) (g : G) : G :=
  (cp.h_fund n (QuotientGroup.mk g)).choose

lemma CortezPetiteFolnerData.fundRep_mem {G : Type*} [Group G] [DecidableEq G]
    (cp : CortezPetiteFolnerData G) (n : ℕ) (g : G) :
    cp.fundRep n g ∈ cp.F n :=
  (cp.h_fund n (QuotientGroup.mk g)).choose_spec.1.1

private lemma CortezPetiteFolnerData.fundRep_quot {G : Type*} [Group G] [DecidableEq G]
    (cp : CortezPetiteFolnerData G) (n : ℕ) (g : G) :
    QuotientGroup.mk (s := cp.H n) (cp.fundRep n g) = QuotientGroup.mk g :=
  (cp.h_fund n (QuotientGroup.mk g)).choose_spec.1.2

private lemma CortezPetiteFolnerData.fundRep_mul_right {G : Type*} [Group G] [DecidableEq G]
    (cp : CortezPetiteFolnerData G) (n : ℕ) (g h : G) (hh : h ∈ cp.H n) :
    cp.fundRep n (g * h) = cp.fundRep n g := by
  have hq : (QuotientGroup.mk (s := cp.H n) (g * h)) = QuotientGroup.mk g :=
    QuotientGroup.eq.mpr (by convert cp.H n |>.inv_mem hh using 1; group)
  exact (cp.h_fund n (QuotientGroup.mk g)).choose_spec.2 (cp.fundRep n (g * h))
    ⟨cp.fundRep_mem n (g * h), (cp.fundRep_quot n (g * h)).trans hq⟩

private lemma CortezPetiteFolnerData.fundRep_of_mem {G : Type*} [Group G] [DecidableEq G]
    (cp : CortezPetiteFolnerData G) (n : ℕ) {f : G} (hf : f ∈ cp.F n) :
    cp.fundRep n f = f :=
  ((cp.h_fund n (QuotientGroup.mk f)).choose_spec.2 f ⟨hf, rfl⟩).symm

/-- Inductive bit-flip sequence `(x^{(k)})_{k ∈ ℕ}` in `{0, 1}^G` constructed in Example 5.1:
`x^{(0)}` is identically `0`, and `x^{(k+1)}` copies `x^{(k)}` on every tile `F_k * v`
(`v ∈ F_{k+1} ∩ H_k`) except `vChoice k` where it takes the bitwise complement `1 - x^{(k)}`,
extended `H_{k+1}`-periodically. -/
noncomputable def bitFlipSeq {G : Type*} [Group G] [DecidableEq G]
    (cp : CortezPetiteFolnerData G)
    (vChoice : ∀ k : ℕ, {v : G // v ∈ cp.F (k + 1) ∧ v ∈ cp.H k}) :
    ℕ → (G → Fin 2)
  | 0 => fun _ ↦ 0
  | k + 1 => fun g ↦
      let f' := cp.fundRep (k + 1) g
      have hex := (cp.h_tiling k f').mp (cp.fundRep_mem (k + 1) g)
      let f := hex.choose
      let v := hex.choose_spec.2.choose
      if v = (vChoice k).1 then 1 - bitFlipSeq cp vChoice k f else bitFlipSeq cp vChoice k f

private lemma bitFlipSeq_periodic {G : Type*} [Group G] [DecidableEq G]
    (cp : CortezPetiteFolnerData G)
    (vChoice : ∀ k : ℕ, {v : G // v ∈ cp.F (k + 1) ∧ v ∈ cp.H k}) (k : ℕ) :
    IsSubgroupPeriodic G (cp.H k) (bitFlipSeq cp vChoice k) := by
  intro h hh
  funext g
  cases k with
  | zero => rfl
  | succ k =>
      change bitFlipSeq cp vChoice (k + 1) (g * h) = bitFlipSeq cp vChoice (k + 1) g
      dsimp only [bitFlipSeq]
      have hrep : cp.fundRep (k + 1) (g * h) = cp.fundRep (k + 1) g :=
        cp.fundRep_mul_right (k + 1) g h hh
      simp only [hrep]

private lemma bitFlipSeq_eval_tile {G : Type*} [Group G] [DecidableEq G]
    (cp : CortezPetiteFolnerData G)
    (vChoice : ∀ k : ℕ, {v : G // v ∈ cp.F (k + 1) ∧ v ∈ cp.H k})
    (k : ℕ) {f v : G} (hf : f ∈ cp.F k) (hvF : v ∈ cp.F (k + 1)) (hvH : v ∈ cp.H k) :
    bitFlipSeq cp vChoice (k + 1) (f * v) =
      if v = (vChoice k).1 then 1 - bitFlipSeq cp vChoice k f else bitFlipSeq cp vChoice k f := by
  have hfv_mem : f * v ∈ cp.F (k + 1) := (cp.h_tiling k (f * v)).mpr ⟨f, hf, v, hvF, hvH, rfl⟩
  dsimp only [bitFlipSeq]
  have hrep : cp.fundRep (k + 1) (f * v) = f * v := cp.fundRep_of_mem (k + 1) hfv_mem
  have hex := (cp.h_tiling k (cp.fundRep (k + 1) (f * v))).mp (cp.fundRep_mem (k + 1) (f * v))
  have hf1 : hex.choose ∈ cp.F k := hex.choose_spec.1
  have hv1F : hex.choose_spec.2.choose ∈ cp.F (k + 1) := hex.choose_spec.2.choose_spec.1
  have hv1H : hex.choose_spec.2.choose ∈ cp.H k := hex.choose_spec.2.choose_spec.2.1
  have heq_prod : hex.choose * hex.choose_spec.2.choose = f * v :=
    hex.choose_spec.2.choose_spec.2.2.trans hrep
  obtain ⟨hf_eq, hv_eq⟩ := cp.h_tiling_unique k _ _ _ _ hf1 hf hv1F hv1H hvF hvH heq_prod
  change (if hex.choose_spec.2.choose = (vChoice k).1
      then 1 - bitFlipSeq cp vChoice k hex.choose
      else bitFlipSeq cp vChoice k hex.choose) = _
  rw [hv_eq, hf_eq]

/-- **Example 5.1 (`arXiv:2510.26572v1`)**: Let `G` be an infinite countable discrete amenable
residually finite group with Cortez–Petite Følner tiling data `(F_n, H_n)` satisfying
`[H_n : H_{n+1}] > 2^n` for all `n`. Then the bit-flip sequence `(x^{(n)})_{n ∈ ℕ}` in `{0, 1}^G`
converges in `D_{B, F}` to a configuration `x` which is generic along `F` for a shift-invariant
Borel probability measure `μ` having zero amenable Kolmogorov–Sinai entropy and discrete
spectrum. -/
theorem example_residuallyFinite_bitFlip_generic
    {G : Type*} [Group G] [Countable G] [Infinite G] [DecidableEq G]
    (cp : CortezPetiteFolnerData G)
    [∀ k : ℕ, DecidablePred (· ∈ cp.H k)]
    (vChoice : ∀ k : ℕ, {v : G // v ∈ cp.F (k + 1) ∧ v ∈ cp.H k})
    (hindex : ∀ k : ℕ, 2 ^ k < ((cp.F (k + 1)).filter fun v ↦ v ∈ cp.H k).card)
    (m : MetricSpace (G → Fin 2))
    (hmet : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace) :
    ∃ x : G → Fin 2,
      Tendsto (fun k ↦ @besicovitchDist G (G → Fin 2) m.toPseudoMetricSpace
        (shiftMulAction G (Fin 2)).toSMul cp.F (bitFlipSeq cp vChoice k) x) atTop (𝓝 0) ∧
      ∃ (μ : ProbabilityMeasure (G → Fin 2))
        (_hμ_inv : @SMulInvariantMeasure G (G → Fin 2) (shiftMulAction G (Fin 2)).toSMul _
          (μ : Measure (G → Fin 2))),
        x ∈ @Gen G (G → Fin 2) _ Pi.topologicalSpace _ _ (shiftMulAction G (Fin 2)) cp.F μ ∧
        @amenableKSEntropy (G → Fin 2) _ G _ (shiftMulAction G (Fin 2))
          (μ : Measure (G → Fin 2)) = 0 ∧
        @HasGroupDiscreteSpectrum G _ (G → Fin 2) _ (shiftMulAction G (Fin 2))
          (@MeasurableConstSMul.mk G (G → Fin 2) (shiftMulAction G (Fin 2)).toSMul _
            fun g ↦ Measurable.of_eval fun h ↦ measurable_pi_apply (h * g))
          (μ : Measure (G → Fin 2)) _ := by
  have : ∀ k : ℕ, (cp.H k).FiniteIndex := cp.h_fin
  have hstep_dbar : ∀ k : ℕ,
      dbarSeqDist cp.F (bitFlipSeq cp vChoice (k + 1)) (bitFlipSeq cp vChoice k) <
        (1 / 2 : ℝ) ^ k := by
    intro k
    let Tk : Finset G := (cp.F (k + 1)).filter fun v ↦ v ∈ cp.H k
    have hFk1_card : (cp.F (k + 1)).card = (cp.F k).card * Tk.card := by
      have himg : ((cp.F k) ×ˢ Tk).image (fun p : G × G ↦ p.1 * p.2) = cp.F (k + 1) := by
        ext g
        simp only [Finset.mem_image, Finset.mem_product, Tk, cp.h_tiling k g]
        exact ⟨fun ⟨p, ⟨hf, hv_mem⟩, hmul⟩ ↦ by
            obtain ⟨hvF, hvH⟩ := Finset.mem_filter.mp hv_mem
            exact ⟨p.1, hf, p.2, hvF, hvH, hmul⟩,
          fun ⟨f, hf, v, hvF, hvH, hmul⟩ ↦
            ⟨(f, v), ⟨hf, Finset.mem_filter.mpr ⟨hvF, hvH⟩⟩, hmul⟩⟩
      have hinj_tk : Set.InjOn (fun p : G × G ↦ p.1 * p.2)
          (((cp.F k) ×ˢ Tk : Finset (G × G)) : Set (G × G)) := by
        intro p₁ hp₁ p₂ hp₂ hmul
        obtain ⟨hf1, hv1_mem⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
        obtain ⟨hf2, hv2_mem⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
        have hv1 := Finset.mem_filter.mp (by simpa only [Tk] using hv1_mem)
        have hv2 := Finset.mem_filter.mp (by simpa only [Tk] using hv2_mem)
        obtain ⟨hf, hv⟩ := cp.h_tiling_unique k p₁.1 p₂.1 p₁.2 p₂.2
          hf1 hf2 hv1.1 hv1.2 hv2.1 hv2.2 hmul
        exact Prod.ext hf hv
      rw [← himg, Finset.card_image_iff.mpr hinj_tk, Finset.card_product]
    have htile_tower : ∀ d : ℕ, ∃ W : Finset G,
        (∀ w ∈ W, w ∈ cp.H (k + 1)) ∧
        ((cp.F (k + 1)) ×ˢ W).image (fun p : G × G ↦ p.1 * p.2) = cp.F (k + 1 + d) ∧
        Function.Injective (fun p : (cp.F (k + 1)) × W ↦ p.1.1 * p.2.1) := by
      intro d
      induction d with
      | zero =>
          refine ⟨{1}, fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; exact (cp.H (k + 1)).one_mem,
            ?_, ?_⟩
          · ext g; simp
          · intro p₁ p₂ hmul
            have hw1 : p₁.2.1 = 1 := Finset.mem_singleton.mp p₁.2.2
            have hw2 : p₂.2.1 = 1 := Finset.mem_singleton.mp p₂.2.2
            simp only [hw1, hw2, mul_one] at hmul
            exact Prod.ext (Subtype.ext hmul) (Subtype.ext (hw1.trans hw2.symm))
      | succ d ih =>
          obtain ⟨W, hW_H, hW_img, hW_inj⟩ := ih
          let m := k + 1 + d
          let Um : Finset G := (cp.F (m + 1)).filter fun u ↦ u ∈ cp.H m
          have hUm_H : ∀ u ∈ Um, u ∈ cp.H (k + 1) := fun u hu ↦
            cp.h_anti (Nat.le_add_right (k + 1) d)
              (Finset.mem_filter.mp (by simpa only [Um] using hu)).2
          refine ⟨(W ×ˢ Um).image (fun q : G × G ↦ q.1 * q.2), ?_, ?_, ?_⟩
          · intro w hw
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw
            obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
            exact (cp.H (k + 1)).mul_mem (hW_H q.1 hq1) (hUm_H q.2 hq2)
          · ext g
            have hm_succ : m + 1 = k + 1 + (d + 1) := by omega
            rw [← hm_succ, cp.h_tiling m g, ← hW_img]
            simp only [Finset.mem_image, Finset.mem_product, Um, Finset.mem_filter]
            constructor
            · rintro ⟨q, ⟨hq1, r, ⟨hr1, hr2F, hr2H⟩, hr_eq⟩, rfl⟩
              refine ⟨q.1 * r.1, ⟨(q.1, r.1), ⟨hq1, hr1⟩, rfl⟩, r.2, hr2F, hr2H, ?_⟩
              rw [← hr_eq]; group
            · rintro ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩, u, huF, huH, rfl⟩
              exact ⟨(p.1, p.2 * u), ⟨hp1, ⟨(p.2, u), ⟨hp2, huF, huH⟩, rfl⟩⟩, by group⟩
          · intro p₁ p₂ hmul
            obtain ⟨q₁, hq1, hq1_eq⟩ := Finset.mem_image.mp p₁.2.2
            obtain ⟨q₂, hq2, hq2_eq⟩ := Finset.mem_image.mp p₂.2.2
            obtain ⟨hq1_1, hq1_2⟩ := Finset.mem_product.mp hq1
            obtain ⟨hq2_1, hq2_2⟩ := Finset.mem_product.mp hq2
            have hu1 := Finset.mem_filter.mp (by simpa only [Um] using hq1_2)
            have hu2 := Finset.mem_filter.mp (by simpa only [Um] using hq2_2)
            have hg1 : p₁.1.1 * q₁.1 ∈ cp.F m := by
              rw [← hW_img]
              exact Finset.mem_image.mpr
                ⟨(p₁.1.1, q₁.1), Finset.mem_product.mpr ⟨p₁.1.2, hq1_1⟩, rfl⟩
            have hg2 : p₂.1.1 * q₂.1 ∈ cp.F m := by
              rw [← hW_img]
              exact Finset.mem_image.mpr
                ⟨(p₂.1.1, q₂.1), Finset.mem_product.mpr ⟨p₂.1.2, hq2_1⟩, rfl⟩
            have heq_assoc : (p₁.1.1 * q₁.1) * q₁.2 = (p₂.1.1 * q₂.1) * q₂.2 := by
              calc (p₁.1.1 * q₁.1) * q₁.2
                  = p₁.1.1 * (q₁.1 * q₁.2) := mul_assoc _ _ _
                _ = p₁.1.1 * p₁.2.1 := by rw [hq1_eq]
                _ = p₂.1.1 * p₂.2.1 := hmul
                _ = p₂.1.1 * (q₂.1 * q₂.2) := by rw [← hq2_eq]
                _ = (p₂.1.1 * q₂.1) * q₂.2 := (mul_assoc _ _ _).symm
            obtain ⟨hg_eq, hu_eq⟩ := cp.h_tiling_unique m _ _ _ _
              hg1 hg2 hu1.1 hu1.2 hu2.1 hu2.2 heq_assoc
            have hp1_eq : (⟨p₁.1, ⟨q₁.1, hq1_1⟩⟩ : (cp.F (k + 1)) × W) = ⟨p₂.1, ⟨q₂.1, hq2_1⟩⟩ :=
              hW_inj hg_eq
            have hprod := Prod.mk.inj hp1_eq
            have hf'_eq : p₁.1 = p₂.1 := hprod.1
            have hw_eq : q₁.1 = q₂.1 := congr_arg Subtype.val hprod.2
            have hp2_eq : p₁.2 = p₂.2 := Subtype.ext (by rw [← hq1_eq, ← hq2_eq, hw_eq, hu_eq])
            exact Prod.ext hf'_eq hp2_eq
    have hratio_ev : ∀ᶠ N in atTop,
        (((cp.F N).filter fun g ↦
            bitFlipSeq cp vChoice (k + 1) g ≠ bitFlipSeq cp vChoice k g).card : ℝ) /
          ((cp.F N).card : ℝ) = 1 / (Tk.card : ℝ) := by
      rw [Filter.eventually_atTop]
      refine ⟨k + 1, fun N hN ↦ ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
      obtain ⟨W, hW_H, hW_img, hW_inj⟩ := htile_tower d
      have hFN_card : (cp.F (k + 1 + d)).card = (cp.F k).card * Tk.card * W.card := by
        have hinj_on : Set.InjOn (fun p : G × G ↦ p.1 * p.2)
            (((cp.F (k + 1)) ×ˢ W : Finset (G × G)) : Set (G × G)) := by
          intro p₁ hp₁ p₂ hp₂ hmul
          obtain ⟨hf1, hw1⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
          obtain ⟨hf2, hw2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
          have heq := hW_inj (a₁ := (⟨p₁.1, hf1⟩, ⟨p₁.2, hw1⟩))
            (a₂ := (⟨p₂.1, hf2⟩, ⟨p₂.2, hw2⟩)) hmul
          exact Prod.ext (congr_arg (fun q ↦ q.1.1) heq) (congr_arg (fun q ↦ q.2.1) heq)
        rw [← hW_img, Finset.card_image_iff.mpr hinj_on, Finset.card_product, hFk1_card]
      let Sdiff := ((cp.F k) ×ˢ W).image (fun p : G × G ↦ (p.1 * (vChoice k).1) * p.2)
      have hSdiff_eq :
          (cp.F (k + 1 + d)).filter
            (fun g ↦ bitFlipSeq cp vChoice (k + 1) g ≠ bitFlipSeq cp vChoice k g) = Sdiff := by
        ext g
        simp only [Finset.mem_filter, ← hW_img, Finset.mem_image, Finset.mem_product, Sdiff]
        constructor
        · rintro ⟨⟨⟨f', w⟩, ⟨hf'F, hwW⟩, rfl⟩, hne⟩
          obtain ⟨f, hfF, v, hvF, hvH, rfl⟩ := (cp.h_tiling k f').mp hf'F
          have hwH : w ∈ cp.H (k + 1) := hW_H w hwW
          have h1 : bitFlipSeq cp vChoice (k + 1) ((f * v) * w) =
              bitFlipSeq cp vChoice (k + 1) (f * v) :=
            congr_fun (bitFlipSeq_periodic cp vChoice (k + 1) w hwH) (f * v)
          have h2 : bitFlipSeq cp vChoice k ((f * v) * w) = bitFlipSeq cp vChoice k f := by
            have h2a : bitFlipSeq cp vChoice k ((f * v) * w) = bitFlipSeq cp vChoice k (f * v) :=
              congr_fun (bitFlipSeq_periodic cp vChoice k w (cp.h_anti (Nat.le_succ k) hwH)) (f * v)
            have h2b : bitFlipSeq cp vChoice k (f * v) = bitFlipSeq cp vChoice k f :=
              congr_fun (bitFlipSeq_periodic cp vChoice k v hvH) f
            exact h2a.trans h2b
          rw [h1, h2, bitFlipSeq_eval_tile cp vChoice k hfF hvF hvH] at hne
          have hv_eq : v = (vChoice k).1 := by
            by_contra hv_ne
            simp [hv_ne] at hne
          exact ⟨(f, w), ⟨hfF, hwW⟩, by rw [hv_eq]⟩
        · rintro ⟨⟨f, w⟩, ⟨hfF, hwW⟩, rfl⟩
          have hwH : w ∈ cp.H (k + 1) := hW_H w hwW
          have hv_mem : f * (vChoice k).1 ∈ cp.F (k + 1) :=
            (cp.h_tiling k _).mpr ⟨f, hfF, (vChoice k).1, (vChoice k).2.1, (vChoice k).2.2, rfl⟩
          refine ⟨⟨(f * (vChoice k).1, w), ⟨hv_mem, hwW⟩, rfl⟩, ?_⟩
          have h1 : bitFlipSeq cp vChoice (k + 1) ((f * (vChoice k).1) * w) =
              1 - bitFlipSeq cp vChoice k f := by
            have h1a : bitFlipSeq cp vChoice (k + 1) ((f * (vChoice k).1) * w) =
                bitFlipSeq cp vChoice (k + 1) (f * (vChoice k).1) :=
              congr_fun (bitFlipSeq_periodic cp vChoice (k + 1) w hwH) (f * (vChoice k).1)
            rw [h1a, bitFlipSeq_eval_tile cp vChoice k hfF (vChoice k).2.1 (vChoice k).2.2]
            simp
          have h2 : bitFlipSeq cp vChoice k ((f * (vChoice k).1) * w) =
              bitFlipSeq cp vChoice k f := by
            have h2a : bitFlipSeq cp vChoice k ((f * (vChoice k).1) * w) =
                bitFlipSeq cp vChoice k (f * (vChoice k).1) :=
              congr_fun
                (bitFlipSeq_periodic cp vChoice k w (cp.h_anti (Nat.le_succ k) hwH))
                (f * (vChoice k).1)
            have h2b : bitFlipSeq cp vChoice k (f * (vChoice k).1) =
                bitFlipSeq cp vChoice k f :=
              congr_fun (bitFlipSeq_periodic cp vChoice k (vChoice k).1 (vChoice k).2.2) f
            exact h2a.trans h2b
          rw [h1, h2]
          generalize bitFlipSeq cp vChoice k f = b
          fin_cases b <;> decide
      have hSdiff_card : Sdiff.card = (cp.F k).card * W.card := by
        dsimp only [Sdiff]
        have hinj_s : Set.InjOn (fun p : G × G ↦ (p.1 * (vChoice k).1) * p.2)
            (((cp.F k) ×ˢ W : Finset (G × G)) : Set (G × G)) := by
          intro p₁ hp₁ p₂ hp₂ hmul
          obtain ⟨hf1, hw1⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
          obtain ⟨hf2, hw2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
          have hf1' : p₁.1 * (vChoice k).1 ∈ cp.F (k + 1) :=
            (cp.h_tiling k _).mpr ⟨p₁.1, hf1, (vChoice k).1, (vChoice k).2.1, (vChoice k).2.2, rfl⟩
          have hf2' : p₂.1 * (vChoice k).1 ∈ cp.F (k + 1) :=
            (cp.h_tiling k _).mpr ⟨p₂.1, hf2, (vChoice k).1, (vChoice k).2.1, (vChoice k).2.2, rfl⟩
          have heq := hW_inj (a₁ := (⟨p₁.1 * (vChoice k).1, hf1'⟩, ⟨p₁.2, hw1⟩))
            (a₂ := (⟨p₂.1 * (vChoice k).1, hf2'⟩, ⟨p₂.2, hw2⟩)) hmul
          have hprod1 : p₁.1 * (vChoice k).1 = p₂.1 * (vChoice k).1 :=
            congr_arg (fun q ↦ q.1.1) heq
          have hw_eq : p₁.2 = p₂.2 := congr_arg (fun q ↦ q.2.1) heq
          exact Prod.ext (mul_right_cancel hprod1) hw_eq
        rw [Finset.card_image_iff.mpr hinj_s, Finset.card_product]
      rw [hSdiff_eq, hSdiff_card, hFN_card]
      push_cast
      have hFk_ne : ((cp.F k).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (cp.hF.1 k).card_pos.ne'
      have hW_ne : (W.card : ℝ) ≠ 0 := by
        have hW_pos : 0 < W.card := by
          by_contra h0
          simp only [not_lt, Nat.le_zero] at h0
          have hFN_pos := (cp.hF.1 (k + 1 + d)).card_pos
          rw [hFN_card, h0, mul_zero] at hFN_pos
          omega
        exact Nat.cast_ne_zero.mpr hW_pos.ne'
      have hTk_ne : (Tk.card : ℝ) ≠ 0 := by
        have hTk_pos : 0 < Tk.card := Nat.zero_lt_of_lt (hindex k)
        exact Nat.cast_ne_zero.mpr hTk_pos.ne'
      field_simp [hFk_ne, hW_ne, hTk_ne]
    rw [dbarSeqDist_def, upperAsympDensityF_eq_limsup_filter_ex]
    have hconst_lim :
        Tendsto (fun N : ℕ ↦
          (((cp.F N).filter fun g ↦
              bitFlipSeq cp vChoice (k + 1) g ≠ bitFlipSeq cp vChoice k g).card : ℝ) /
            ((cp.F N).card : ℝ))
        atTop (𝓝 (1 / (Tk.card : ℝ))) :=
      tendsto_const_nhds.congr' (by filter_upwards [hratio_ev] with N hN; exact hN.symm)
    rw [hconst_lim.limsup_eq]
    have hTk_gt : ((2 : ℝ) ^ k) < (Tk.card : ℝ) := by exact_mod_cast hindex k
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc 1 / (Tk.card : ℝ)
        < 1 / ((2 : ℝ) ^ k) := one_div_lt_one_div_of_lt hpow_pos hTk_gt
      _ = (1 / 2 : ℝ) ^ k := by rw [one_div_pow]
  obtain ⟨x, hdbar_lim⟩ := exists_tendsto_dbarSeqDist_of_cauchy cp.hF hstep_dbar
  exact ⟨x, exists_generic_zeroEntropy_discreteSpectrum_of_dbar_periodic_limit
    m hmet cp.hF cp.H (bitFlipSeq_periodic cp vChoice) hdbar_lim⟩

end ExampleResiduallyFinite

/-! ### 2. Example 5.2 (`\label{visible}`): Visible Lattice Points in $\mathbb{Z}^2$ -/

section ExampleVisibleLattice

private lemma prime_nth_prime (n : ℕ) : Nat.Prime (Nat.nth Nat.Prime n) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

/-- The set `V = {(m, n) ∈ ℤ × ℤ | gcd(m, n) = 1}` of lattice points visible from the origin in
`ℤ²` (Example 5.2 `\label{visible}` and Figure 1 `\label{fig:coprime_lattice_view}`). -/
def visibleLatticePoints : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | Int.gcd p.1 p.2 = 1}

theorem visibleLatticePoints_def :
    visibleLatticePoints = {p : ℤ × ℤ | Int.gcd p.1 p.2 = 1} := rfl

@[simp, grind =]
theorem mem_visibleLatticePoints_iff {p : ℤ × ℤ} :
    p ∈ visibleLatticePoints ↔ Int.gcd p.1 p.2 = 1 := Iff.rfl

/-- Characterization `V = ℤ² \ ⋃_i p_i ℤ²` of visible lattice points via the increasing sequence
`(p_i)_{i ∈ ℕ}` of all primes (`Nat.nth Nat.Prime`). -/
theorem mem_visibleLatticePoints_iff_not_prime_dvd (p : ℤ × ℤ) :
    p ∈ visibleLatticePoints ↔
      ∀ i : ℕ, ¬ (((Nat.nth Nat.Prime i : ℤ) ∣ p.1) ∧ ((Nat.nth Nat.Prime i : ℤ) ∣ p.2)) := by
  rw [mem_visibleLatticePoints_iff]
  constructor
  · intro hgcd i ⟨hd1, hd2⟩
    have hd_nat : Nat.nth Nat.Prime i ∣ Int.gcd p.1 p.2 :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hd1) (Int.natCast_dvd.mp hd2)
    rw [hgcd, Nat.dvd_one] at hd_nat
    exact (prime_nth_prime i).ne_one hd_nat
  · intro hall
    by_contra hne
    by_cases h0 : Int.gcd p.1 p.2 = 0
    · obtain ⟨hp1, hp2⟩ := Int.gcd_eq_zero_iff.mp h0
      have hidx : ∃ i : ℕ, Nat.nth Nat.Prime i = 2 := ⟨0, Nat.nth_prime_zero_eq_two⟩
      obtain ⟨i, hi⟩ := hidx
      refine hall i ⟨?_, ?_⟩ <;> simp [hp1, hp2]
    · obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
      let i : ℕ := Nat.count Nat.Prime q
      have hi : Nat.nth Nat.Prime i = q := Nat.nth_count hq_prime
      refine hall i ⟨?_, ?_⟩
      · rw [hi]
        exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
          (hq_dvd.trans (Nat.gcd_dvd_left p.1.natAbs p.2.natAbs)))
      · rw [hi]
        exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
          (hq_dvd.trans (Nat.gcd_dvd_right p.1.natAbs p.2.natAbs)))

/-- Standard symmetric square Følner sequence `F_N = [-N, N]^2` in `Multiplicative (ℤ × ℤ)`. -/
def squareFolnerZ2 (N : ℕ) : Finset (Multiplicative (ℤ × ℤ)) :=
  ((Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ))).image
    Multiplicative.ofAdd

private lemma card_squareFolnerZ2 (N : ℕ) :
    (squareFolnerZ2 N).card = (2 * N + 1) ^ 2 := by
  dsimp only [squareFolnerZ2]
  rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, Finset.card_product,
    Int.card_Icc]
  have h1 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [h1, sq]

/-- `squareFolnerZ2` is a left Følner sequence on `Multiplicative (ℤ × ℤ)`. -/
theorem isLeftFolnerSeq_squareFolnerZ2 : IsLeftFolnerSeq squareFolnerZ2 := by
  refine ⟨fun N ↦ ?_, fun h ↦ ?_⟩
  · rw [← Finset.card_pos, card_squareFolnerZ2]
    positivity
  · let a : ℤ := (Multiplicative.toAdd h).1
    let b : ℤ := (Multiplicative.toAdd h).2
    let C : ℝ := 4 * ((a.natAbs : ℝ) + (b.natAbs : ℝ))
    have hbound : ∀ N : ℕ,
        ((symmDiff (h • squareFolnerZ2 N) (squareFolnerZ2 N)).card : ℝ) /
          ((squareFolnerZ2 N).card : ℝ) ≤ C / (2 * (N : ℝ) + 1) := by
      intro N
      let IN := Finset.Icc (-(N : ℤ)) (N : ℤ)
      let B1 := IN.filter fun x ↦ x + a ∉ IN ∨ x - a ∉ IN
      let B2 := IN.filter fun y ↦ y + b ∉ IN ∨ y - b ∉ IN
      have hB1_card : B1.card ≤ 2 * a.natAbs := by
        have hsub1 : B1 ⊆ (Finset.Icc (-(N : ℤ)) (-(N : ℤ) + (a.natAbs : ℤ) - 1)) ∪
            (Finset.Icc ((N : ℤ) - (a.natAbs : ℤ) + 1) (N : ℤ)) := by
          intro x hx
          obtain ⟨hxI, hbad⟩ := Finset.mem_filter.mp hx
          obtain ⟨hxlo, hxhi⟩ := Finset.mem_Icc.mp hxI
          simp only [IN, Finset.mem_Icc, not_and_or, not_le] at hbad
          rcases hbad with (h1 | h2) | (h3 | h4)
          · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hxlo, by omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hxhi⟩)
          · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hxlo, by omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hxhi⟩)
        have h1 : B1.card ≤
            (Finset.Icc (-(N : ℤ)) (-(N : ℤ) + (a.natAbs : ℤ) - 1)).card +
              (Finset.Icc ((N : ℤ) - (a.natAbs : ℤ) + 1) (N : ℤ)).card :=
          (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
        rw [Int.card_Icc, Int.card_Icc] at h1
        omega
      have hB2_card : B2.card ≤ 2 * b.natAbs := by
        have hsub2 : B2 ⊆ (Finset.Icc (-(N : ℤ)) (-(N : ℤ) + (b.natAbs : ℤ) - 1)) ∪
            (Finset.Icc ((N : ℤ) - (b.natAbs : ℤ) + 1) (N : ℤ)) := by
          intro y hy
          obtain ⟨hyI, hbad⟩ := Finset.mem_filter.mp hy
          obtain ⟨hylo, hyhi⟩ := Finset.mem_Icc.mp hyI
          simp only [IN, Finset.mem_Icc, not_and_or, not_le] at hbad
          rcases hbad with (h1 | h2) | (h3 | h4)
          · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hylo, by omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hyhi⟩)
          · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hylo, by omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hyhi⟩)
        have h1 : B2.card ≤
            (Finset.Icc (-(N : ℤ)) (-(N : ℤ) + (b.natAbs : ℤ) - 1)).card +
              (Finset.Icc ((N : ℤ) - (b.natAbs : ℤ) + 1) (N : ℤ)).card :=
          (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
        rw [Int.card_Icc, Int.card_Icc] at h1
        omega
      let Sbdry := ((B1 ×ˢ IN) ∪ (IN ×ˢ B2)).image Multiplicative.ofAdd
      have hsymm_sub : symmDiff (h • squareFolnerZ2 N) (squareFolnerZ2 N) ⊆
          (h • Sbdry) ∪ Sbdry := by
        intro u hu
        rcases Finset.mem_symmDiff.mp hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
        · refine Finset.mem_union_left _ ?_
          obtain ⟨g, hgF, rfl⟩ := Finset.mem_smul_finset.mp hu1
          obtain ⟨p, hpI, rfl⟩ := Finset.mem_image.mp hgF
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpI
          refine Finset.mem_smul_finset.mpr ⟨Multiplicative.ofAdd p, ?_, rfl⟩
          refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
          have hnot_prod : ¬ (a + p.1 ∈ IN ∧ b + p.2 ∈ IN) := fun hboth ↦
            hu2 (Finset.mem_image.mpr ⟨(a + p.1, b + p.2), Finset.mem_product.mpr hboth, rfl⟩)
          rw [not_and_or] at hnot_prod
          rcases hnot_prod with h1 | h2
          · exact Finset.mem_union_left _
              (Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr
                  ⟨by simpa only [IN] using hp1, Or.inl (by simpa [add_comm] using h1)⟩, hp2⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_product.mpr
                ⟨hp1, Finset.mem_filter.mpr
                  ⟨by simpa only [IN] using hp2, Or.inl (by simpa [add_comm] using h2)⟩⟩)
        · refine Finset.mem_union_right _ ?_
          obtain ⟨p, hpI, rfl⟩ := Finset.mem_image.mp hu1
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpI
          refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
          have hnot_prod : ¬ (p.1 - a ∈ IN ∧ p.2 - b ∈ IN) := fun hboth ↦ by
            refine hu2 (Finset.mem_smul_finset.mpr
              ⟨Multiplicative.ofAdd (p.1 - a, p.2 - b),
                Finset.mem_image.mpr ⟨(p.1 - a, p.2 - b), Finset.mem_product.mpr hboth, rfl⟩, ?_⟩)
            apply Multiplicative.toAdd.injective
            ext <;> simp [a, b]
          rw [not_and_or] at hnot_prod
          rcases hnot_prod with h1 | h2
          · exact Finset.mem_union_left _
              (Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨by simpa only [IN] using hp1, Or.inr h1⟩, hp2⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_product.mpr
                ⟨hp1, Finset.mem_filter.mpr ⟨by simpa only [IN] using hp2, Or.inr h2⟩⟩)
      have hsymm_card :
          ((symmDiff (h • squareFolnerZ2 N) (squareFolnerZ2 N)).card : ℝ) ≤
            C * (2 * (N : ℝ) + 1) := by
        have hS_card : Sbdry.card ≤ B1.card * IN.card + IN.card * B2.card := by
          dsimp only [Sbdry]
          refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
          rw [Finset.card_product, Finset.card_product]
        have h1 : (symmDiff (h • squareFolnerZ2 N) (squareFolnerZ2 N)).card ≤
            2 * (B1.card * IN.card + IN.card * B2.card) := by
          refine (Finset.card_le_card hsymm_sub).trans ?_
          refine (Finset.card_union_le _ _).trans ?_
          rw [Finset.card_smul_finset]
          omega
        have hIN_card : IN.card = 2 * N + 1 := by
          dsimp only [IN]; rw [Int.card_Icc]; omega
        have h2 : (symmDiff (h • squareFolnerZ2 N) (squareFolnerZ2 N)).card ≤
            2 * (2 * a.natAbs + 2 * b.natAbs) * (2 * N + 1) := by
          rw [hIN_card] at h1
          nlinarith
        have h3 : ((symmDiff (h • squareFolnerZ2 N) (squareFolnerZ2 N)).card : ℝ) ≤
            ((2 * (2 * a.natAbs + 2 * b.natAbs) : ℕ) : ℝ) * ((2 * N + 1 : ℕ) : ℝ) := by
          exact_mod_cast h2
        push_cast at h3
        dsimp only [C]
        linarith
      rw [card_squareFolnerZ2]
      push_cast
      have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
      calc ((symmDiff (h • squareFolnerZ2 N) (squareFolnerZ2 N)).card : ℝ) /
            ((2 * (N : ℝ) + 1) ^ 2)
          ≤ (C * (2 * (N : ℝ) + 1)) / ((2 * (N : ℝ) + 1) ^ 2) :=
            div_le_div_of_nonneg_right hsymm_card (by positivity)
        _ = C / (2 * (N : ℝ) + 1) := by
            rw [sq, mul_div_mul_right _ _ hpos.ne']
    have hlim_C : Tendsto (fun N : ℕ ↦ C / (2 * (N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1
          (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
    refine squeeze_zero (fun N ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hbound hlim_C

/-- The visible-point indicator configuration `v ∈ {0, 1}^{ℤ²}` (`1` on `V`, `0` elsewhere). -/
noncomputable def visibleConfig : Multiplicative (ℤ × ℤ) → Fin 2 := by
  classical
  exact fun g ↦ if (Multiplicative.toAdd g) ∈ visibleLatticePoints then 1 else 0

/-- The `n`-th prime-sieve approximating configuration `x^{(n)} ∈ {0, 1}^{ℤ²}`, equal to `1` on
`ℤ² \ ⋃_{i ≤ n} p_i ℤ²` and `0` otherwise. -/
noncomputable def visibleApproxConfig (n : ℕ) : Multiplicative (ℤ × ℤ) → Fin 2 :=
  fun g ↦
    if ∀ i ∈ Finset.range (n + 1),
        ¬ (((Nat.nth Nat.Prime i : ℤ) ∣ (Multiplicative.toAdd g).1) ∧
          ((Nat.nth Nat.Prime i : ℤ) ∣ (Multiplicative.toAdd g).2)) then 1 else 0

/-- The period lattice `(∏_{i ≤ n} p_i) ℤ²` as a subgroup of `Multiplicative (ℤ × ℤ)`. -/
noncomputable def visiblePeriodSubgroup (n : ℕ) : Subgroup (Multiplicative (ℤ × ℤ)) where
  carrier := {g | ((∏ i ∈ Finset.range (n + 1), Nat.nth Nat.Prime i : ℕ) : ℤ) ∣
      (Multiplicative.toAdd g).1 ∧
    ((∏ i ∈ Finset.range (n + 1), Nat.nth Nat.Prime i : ℕ) : ℤ) ∣
      (Multiplicative.toAdd g).2}
  one_mem' := ⟨dvd_zero _, dvd_zero _⟩
  mul_mem' := fun ha hb ↦ ⟨dvd_add ha.1 hb.1, dvd_add ha.2 hb.2⟩
  inv_mem' := fun ha ↦ ⟨dvd_neg.mpr ha.1, dvd_neg.mpr ha.2⟩

private lemma visiblePeriodSubgroup_finiteIndex (n : ℕ) :
    (visiblePeriodSubgroup n).FiniteIndex := by
  let Pn : ℕ := ∏ i ∈ Finset.range (n + 1), Nat.nth Nat.Prime i
  have hPn_pos : 0 < Pn :=
    Finset.prod_pos fun i _ ↦ (prime_nth_prime i).pos
  have : NeZero Pn := ⟨hPn_pos.ne'⟩
  let φ : Multiplicative (ℤ × ℤ) →* Multiplicative (ZMod Pn × ZMod Pn) :=
    { toFun := fun g ↦ Multiplicative.ofAdd
        (((Multiplicative.toAdd g).1 : ZMod Pn), ((Multiplicative.toAdd g).2 : ZMod Pn))
      map_one' := by
        apply Multiplicative.toAdd.injective
        ext <;> simp
      map_mul' := fun g₁ g₂ ↦ by
        apply Multiplicative.toAdd.injective
        ext <;> simp [Int.cast_add] }
  have hker : φ.ker = visiblePeriodSubgroup n := by
    ext g
    rw [MonoidHom.mem_ker]
    constructor
    · intro hg
      have h1 := congr_arg Multiplicative.toAdd hg
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one,
        Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      exact h1
    · rintro ⟨hd1, hd2⟩
      apply Multiplicative.toAdd.injective
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one,
        Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨hd1, hd2⟩
  have : Finite (Multiplicative (ℤ × ℤ) ⧸ φ.ker) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective φ)
  rw [← hker]
  exact Subgroup.finiteIndex_of_finite_quotient

private lemma visibleApproxConfig_periodic (n : ℕ) :
    IsSubgroupPeriodic (Multiplicative (ℤ × ℤ)) (visiblePeriodSubgroup n)
      (visibleApproxConfig n) := by
  intro h hh
  funext g
  change visibleApproxConfig n (g * h) = visibleApproxConfig n g
  dsimp only [visibleApproxConfig]
  congr 1
  refine propext (forall₂_congr fun i hi ↦ ?_)
  have hip_dvd : (Nat.nth Nat.Prime i : ℤ) ∣
      ((∏ j ∈ Finset.range (n + 1), Nat.nth Nat.Prime j : ℕ) : ℤ) :=
    Int.natCast_dvd.mpr (Finset.dvd_prod_of_mem _ hi)
  have h1 : (Nat.nth Nat.Prime i : ℤ) ∣ (Multiplicative.toAdd (g * h)).1 ↔
      (Nat.nth Nat.Prime i : ℤ) ∣ (Multiplicative.toAdd g).1 := by
    change (Nat.nth Nat.Prime i : ℤ) ∣ (Multiplicative.toAdd g).1 + (Multiplicative.toAdd h).1 ↔ _
    exact ⟨fun hd ↦ (dvd_add_left (hip_dvd.trans hh.1)).mp hd,
      fun hd ↦ dvd_add hd (hip_dvd.trans hh.1)⟩
  have h2 : (Nat.nth Nat.Prime i : ℤ) ∣ (Multiplicative.toAdd (g * h)).2 ↔
      (Nat.nth Nat.Prime i : ℤ) ∣ (Multiplicative.toAdd g).2 := by
    change (Nat.nth Nat.Prime i : ℤ) ∣ (Multiplicative.toAdd g).2 + (Multiplicative.toAdd h).2 ↔ _
    exact ⟨fun hd ↦ (dvd_add_left (hip_dvd.trans hh.2)).mp hd,
      fun hd ↦ dvd_add hd (hip_dvd.trans hh.2)⟩
  rw [h1, h2]

private def visiblePrimeBox (N q : ℕ) : Finset (Multiplicative (ℤ × ℤ)) :=
  let Mq := Finset.Icc (-(N : ℤ) / (q : ℤ)) ((N : ℤ) / (q : ℤ))
  (Mq ×ˢ Mq).image fun ab ↦ Multiplicative.ofAdd ((q : ℤ) * ab.1, (q : ℤ) * ab.2)

/-- Quantitative $\bar{d}_{\mathcal{F}}$ bound `d̄_F(x^{(n)}, v) ≤ 4 / p_n` and convergence
`d̄_F(x^{(n)}, v) → 0` as `n → ∞` for the visible lattice point approximations in Example 5.2. -/
theorem tendsto_dbarSeqDist_visibleApproxConfig :
    Tendsto (fun n ↦ dbarSeqDist squareFolnerZ2 (visibleApproxConfig n) visibleConfig)
      atTop (𝓝 0) := by
  have hbound_n : ∀ n : ℕ,
      dbarSeqDist squareFolnerZ2 (visibleApproxConfig n) visibleConfig ≤
        4 / (Nat.nth Nat.Prime n : ℝ) := by
    intro n
    let pn : ℕ := Nat.nth Nat.Prime n
    have hpn_pos : (0 : ℝ) < pn := Nat.cast_pos.mpr (prime_nth_prime n).pos
    have hN_ev : ∀ᶠ N in atTop,
        (((squareFolnerZ2 N).filter fun g ↦
            visibleApproxConfig n g ≠ visibleConfig g).card : ℝ) /
          ((squareFolnerZ2 N).card : ℝ) ≤
        1 / ((2 * (N : ℝ) + 1) ^ 2) + 4 / (pn : ℝ) := by
      rw [Filter.eventually_atTop]
      refine ⟨1, fun N hN ↦ ?_⟩
      have hdiscr_sub :
          (squareFolnerZ2 N).filter (fun g ↦ visibleApproxConfig n g ≠ visibleConfig g) ⊆
            {Multiplicative.ofAdd ((0 : ℤ), (0 : ℤ))} ∪
              ((Finset.Ioc pn N).biUnion fun q ↦ visiblePrimeBox N q) := by
        intro g hg
        obtain ⟨hgF, hg_ne⟩ := Finset.mem_filter.mp hg
        obtain ⟨p, hpI, rfl⟩ := Finset.mem_image.mp hgF
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpI
        obtain ⟨hp1_lo, hp1_hi⟩ := Finset.mem_Icc.mp hp1
        obtain ⟨hp2_lo, hp2_hi⟩ := Finset.mem_Icc.mp hp2
        by_cases hp0 : p = (0, 0)
        · subst hp0
          exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
          have hex_i : ∃ i : ℕ, n < i ∧
              ((Nat.nth Nat.Prime i : ℤ) ∣ p.1) ∧ ((Nat.nth Nat.Prime i : ℤ) ∣ p.2) := by
            by_contra hall
            push Not at hall
            have hiff : p ∈ visibleLatticePoints ↔
                ∀ i ∈ Finset.range (n + 1),
                  ¬ (((Nat.nth Nat.Prime i : ℤ) ∣ p.1) ∧ ((Nat.nth Nat.Prime i : ℤ) ∣ p.2)) := by
              rw [mem_visibleLatticePoints_iff_not_prime_dvd]
              refine ⟨fun h i _ ↦ h i, fun h i hi_both ↦ ?_⟩
              by_cases hle : i ≤ n
              · exact h i (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hi_both
              · exact hall i (Nat.lt_of_not_ge hle) hi_both.1 hi_both.2
            simp only [visibleApproxConfig, visibleConfig, toAdd_ofAdd, hiff] at hg_ne
            exact hg_ne rfl
          obtain ⟨i, hi_gt, hd1, hd2⟩ := hex_i
          let q : ℕ := Nat.nth Nat.Prime i
          have hq_gt_pn : pn < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime hi_gt
          obtain ⟨a, ha⟩ := hd1
          obtain ⟨b, hb⟩ := hd2
          have hq_pos : (0 : ℤ) < q := Int.natCast_pos.mpr (prime_nth_prime i).pos
          have hq_le_N : q ≤ N := by
            by_contra hgtN
            push Not at hgtN
            have ha0 : a = 0 := by nlinarith
            have hb0 : b = 0 := by nlinarith
            exact hp0 (Prod.ext (by simp [ha, ha0]) (by simp [hb, hb0]))
          refine ⟨q, Finset.mem_Ioc.mpr ⟨hq_gt_pn, hq_le_N⟩, ?_⟩
          dsimp only [visiblePrimeBox]
          refine Finset.mem_image.mpr ⟨(a, b), ?_, congr_arg Multiplicative.ofAdd
            (Prod.ext ha.symm hb.symm)⟩
          refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
          · exact (Int.ediv_le_ediv hq_pos (by linarith)).trans_eq
              (Int.mul_ediv_cancel_left a hq_pos.ne')
          · exact (Int.mul_ediv_cancel_left a hq_pos.ne').symm.trans_le
              (Int.ediv_le_ediv hq_pos (by linarith))
          · exact (Int.ediv_le_ediv hq_pos (by linarith)).trans_eq
              (Int.mul_ediv_cancel_left b hq_pos.ne')
          · exact (Int.mul_ediv_cancel_left b hq_pos.ne').symm.trans_le
              (Int.ediv_le_ediv hq_pos (by linarith))
      have hcard_q : ∀ q ∈ Finset.Ioc pn N,
          ((visiblePrimeBox N q).card : ℝ) ≤ 16 * ((N : ℝ) ^ 2) / ((q : ℝ) ^ 2) := by
        intro q hq
        obtain ⟨hq_gt, hq_le⟩ := Finset.mem_Ioc.mp hq
        have hq_pos_nat : 0 < q := lt_trans (prime_nth_prime n).pos hq_gt
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos_nat
        have hq_z : (0 : ℤ) < q := Int.natCast_pos.mpr hq_pos_nat
        let Mq := Finset.Icc (-(N : ℤ) / (q : ℤ)) ((N : ℤ) / (q : ℤ))
        have hMq_card : (Mq.card : ℝ) ≤ 4 * ((N : ℝ) / (q : ℝ)) := by
          have hlo : -((N : ℤ) / (q : ℤ)) - 1 ≤ -(N : ℤ) / (q : ℤ) := by
            have hlt : (N : ℤ) < ((N : ℤ) / (q : ℤ) + 1) * (q : ℤ) :=
              Int.lt_ediv_add_one_mul_self (N : ℤ) hq_z
            have hmul_le : (-((N : ℤ) / (q : ℤ)) - 1) * (q : ℤ) ≤ -(N : ℤ) := by linarith
            exact (Int.mul_ediv_cancel (-((N : ℤ) / (q : ℤ)) - 1) hq_z.ne').symm.trans_le
              (Int.ediv_le_ediv hq_z hmul_le)
          have hcard1 : Mq.card ≤ (2 * ((N : ℤ) / (q : ℤ)) + 2).toNat := by
            dsimp only [Mq]; rw [Int.card_Icc]; omega
          have hdiv_real : (((N : ℤ) / (q : ℤ) : ℤ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := by
            rw [le_div_iff₀ hq_pos]
            exact_mod_cast Int.ediv_mul_le (N : ℤ) hq_z.ne'
          have h1_le : (1 : ℝ) ≤ (N : ℝ) / (q : ℝ) :=
            (one_le_div hq_pos).mpr (Nat.cast_le.mpr hq_le)
          have hcard2 : (Mq.card : ℝ) ≤ 2 * (((N : ℤ) / (q : ℤ) : ℤ) : ℝ) + 2 := by
            have h1_cast : (Mq.card : ℝ) ≤ ((2 * ((N : ℤ) / (q : ℤ)) + 2).toNat : ℝ) :=
              Nat.cast_le.mpr hcard1
            have hnonneg : (0 : ℤ) ≤ 2 * ((N : ℤ) / (q : ℤ)) + 2 := by
              have : 0 ≤ (N : ℤ) / (q : ℤ) := Int.ediv_nonneg (Nat.cast_nonneg _) hq_z.le
              omega
            have h2_cast : ((2 * ((N : ℤ) / (q : ℤ)) + 2).toNat : ℝ) =
                2 * (((N : ℤ) / (q : ℤ) : ℤ) : ℝ) + 2 := by
              have h_int : ((2 * ((N : ℤ) / (q : ℤ)) + 2).toNat : ℤ) =
                  2 * ((N : ℤ) / (q : ℤ)) + 2 := Int.toNat_of_nonneg hnonneg
              exact_mod_cast h_int
            exact h1_cast.trans_eq h2_cast
          linarith
        have himg_le : ((visiblePrimeBox N q).card : ℝ) ≤ (Mq.card : ℝ) ^ 2 := by
          dsimp only [visiblePrimeBox]
          have h1 : ((Mq ×ˢ Mq).image fun ab : ℤ × ℤ ↦
              Multiplicative.ofAdd ((q : ℤ) * ab.1, (q : ℤ) * ab.2)).card ≤ Mq.card * Mq.card :=
            Finset.card_image_le.trans_eq (Finset.card_product Mq Mq)
          rw [sq]
          exact_mod_cast h1
        calc ((visiblePrimeBox N q).card : ℝ)
            ≤ (Mq.card : ℝ) ^ 2 := himg_le
          _ ≤ (4 * ((N : ℝ) / (q : ℝ))) ^ 2 := by gcongr
          _ = 16 * ((N : ℝ) ^ 2) / ((q : ℝ) ^ 2) := by ring
      have hsum_inv_sq : ∑ q ∈ Finset.Ioc pn N, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / (pn : ℝ) := by
        have htele : ∀ q ∈ Finset.Ioc pn N,
            (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / ((q : ℝ) - 1) - 1 / (q : ℝ) := by
          intro q hq
          obtain ⟨hq_gt, _⟩ := Finset.mem_Ioc.mp hq
          have hq2 : (2 : ℝ) ≤ q := by
            have : 2 ≤ q := le_of_lt (lt_of_le_of_lt (prime_nth_prime n).two_le hq_gt)
            exact_mod_cast this
          have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
          have hq_pos : (0 : ℝ) < q := by linarith
          have hsub_eq : 1 / ((q : ℝ) - 1) - 1 / (q : ℝ) =
              1 / (((q : ℝ) - 1) * (q : ℝ)) := by
            field_simp [hq1_pos.ne', hq_pos.ne']
            ring
          rw [hsub_eq]
          exact one_div_le_one_div_of_le (mul_pos hq1_pos hq_pos) (by nlinarith)
        calc ∑ q ∈ Finset.Ioc pn N, (1 : ℝ) / ((q : ℝ) ^ 2)
            ≤ ∑ q ∈ Finset.Ioc pn N, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) :=
              Finset.sum_le_sum htele
          _ ≤ 1 / (pn : ℝ) := by
              by_cases hle : pn ≤ N
              · have hico : Finset.Ioc pn N = Finset.Ico (pn + 1) (N + 1) := by
                  ext q; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
                rw [hico]
                have htele_exact : ∀ M : ℕ, pn ≤ M →
                    ∑ k ∈ Finset.Ico (pn + 1) (M + 1),
                      (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
                    1 / (pn : ℝ) - 1 / (M : ℝ) := by
                  intro M hM
                  induction M, hM using Nat.le_induction with
                  | base => simp
                  | succ M hM ih =>
                      rw [Finset.sum_Ico_succ_top (by omega), ih]
                      push_cast
                      ring
                rw [htele_exact N hle]
                linarith [one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N)]
              · rw [Finset.Ioc_eq_empty (not_lt.mpr (Nat.le_of_not_ge hle)), Finset.sum_empty]
                positivity
      have hcard_total :
          (((squareFolnerZ2 N).filter fun g ↦
              visibleApproxConfig n g ≠ visibleConfig g).card : ℝ) ≤
            1 + 16 * ((N : ℝ) ^ 2) / (pn : ℝ) := by
        have h1 : ((squareFolnerZ2 N).filter fun g ↦
            visibleApproxConfig n g ≠ visibleConfig g).card ≤
            1 + ∑ q ∈ Finset.Ioc pn N, (visiblePrimeBox N q).card := by
          refine (Finset.card_le_card hdiscr_sub).trans ?_
          refine (Finset.card_union_le _ _).trans ?_
          rw [Finset.card_singleton]
          exact add_le_add le_rfl Finset.card_biUnion_le
        have h1r :
            (((squareFolnerZ2 N).filter fun g ↦
                visibleApproxConfig n g ≠ visibleConfig g).card : ℝ) ≤
              1 + ∑ q ∈ Finset.Ioc pn N, ((visiblePrimeBox N q).card : ℝ) := by
          exact_mod_cast h1
        calc (((squareFolnerZ2 N).filter fun g ↦
                visibleApproxConfig n g ≠ visibleConfig g).card : ℝ)
            ≤ 1 + ∑ q ∈ Finset.Ioc pn N, (16 * ((N : ℝ) ^ 2) / ((q : ℝ) ^ 2)) :=
              h1r.trans (add_le_add le_rfl (Finset.sum_le_sum hcard_q))
          _ = 1 + (16 * ((N : ℝ) ^ 2)) * ∑ q ∈ Finset.Ioc pn N, (1 : ℝ) / ((q : ℝ) ^ 2) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ ↦ by ring
          _ ≤ 1 + (16 * ((N : ℝ) ^ 2)) * (1 / (pn : ℝ)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_inv_sq (by positivity))
          _ = 1 + 16 * ((N : ℝ) ^ 2) / (pn : ℝ) := by ring
      rw [card_squareFolnerZ2]
      push_cast
      have hdenom_pos : (0 : ℝ) < (2 * (N : ℝ) + 1) ^ 2 := by positivity
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have h4N2_le : 4 * ((N : ℝ) ^ 2) ≤ (2 * (N : ℝ) + 1) ^ 2 := by nlinarith
      calc (((squareFolnerZ2 N).filter fun g ↦
              visibleApproxConfig n g ≠ visibleConfig g).card : ℝ) /
            ((2 * (N : ℝ) + 1) ^ 2)
          ≤ (1 + 16 * ((N : ℝ) ^ 2) / (pn : ℝ)) / ((2 * (N : ℝ) + 1) ^ 2) :=
            div_le_div_of_nonneg_right hcard_total hdenom_pos.le
        _ = 1 / ((2 * (N : ℝ) + 1) ^ 2) +
              (16 * ((N : ℝ) ^ 2) / (pn : ℝ)) / ((2 * (N : ℝ) + 1) ^ 2) := add_div _ _ _
        _ ≤ 1 / ((2 * (N : ℝ) + 1) ^ 2) +
              (16 * ((N : ℝ) ^ 2) / (pn : ℝ)) / (4 * ((N : ℝ) ^ 2)) := by
            refine add_le_add le_rfl ?_
            have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) h4N2_le
        _ = 1 / ((2 * (N : ℝ) + 1) ^ 2) + 4 / (pn : ℝ) := by
            congr 1
            have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
            field_simp [hN_ne, hpn_pos.ne']
            norm_num
    have hlim_N :
        Tendsto (fun N : ℕ ↦ 1 / ((2 * (N : ℝ) + 1) ^ 2) + 4 / (pn : ℝ)) atTop
          (𝓝 (4 / (pn : ℝ))) := by
      have h0 : Tendsto (fun N : ℕ ↦ 1 / ((2 * (N : ℝ) + 1) ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_mono
            (fun N : ℕ ↦ show (N : ℝ) ≤ (2 * (N : ℝ) + 1) ^ 2 by
              nlinarith [Nat.cast_nonneg (α := ℝ) N])
            tendsto_natCast_atTop_atTop)
      simpa only [zero_add] using h0.add (tendsto_const_nhds (x := 4 / (pn : ℝ)))
    rw [dbarSeqDist_def, upperAsympDensityF_eq_limsup_filter_ex]
    calc Filter.limsup
          (fun N : ℕ ↦ (((squareFolnerZ2 N).filter fun g ↦
              visibleApproxConfig n g ≠ visibleConfig g).card : ℝ) /
            ((squareFolnerZ2 N).card : ℝ)) atTop
        ≤ Filter.limsup
            (fun N : ℕ ↦ 1 / ((2 * (N : ℝ) + 1) ^ 2) + 4 / (pn : ℝ)) atTop :=
          limsup_le_limsup hN_ev
            (isCoboundedUnder_le_of_le atTop fun _ ↦ by positivity)
            ⟨1 + 4 / (pn : ℝ), eventually_map.mpr (Eventually.of_forall fun N ↦ by
              have h1 : 1 / ((2 * (N : ℝ) + 1) ^ 2) ≤ 1 :=
                div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
              linarith)⟩
      _ = 4 / (pn : ℝ) := hlim_N.limsup_eq
  have hlim_pn : Tendsto (fun n : ℕ ↦ 4 / (Nat.nth Nat.Prime n : ℝ)) atTop (𝓝 0) := by
    have hpn_atTop : Tendsto (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (StrictMono.tendsto_atTop (Nat.nth_strictMono Nat.infinite_setOfPred_prime))
    exact tendsto_const_nhds.div_atTop hpn_atTop
  exact squeeze_zero (fun n ↦ dbarSeqDist_nonneg _ _ _) hbound_n hlim_pn

/-- **Example 5.2 (`\label{visible}`)**: For the `ℤ²`-shift on `{0, 1}^{ℤ²}` along the square
Følner sequence `squareFolnerZ2`, the periodic approximations `visibleApproxConfig n` converge to
the visible-lattice-point configuration `visibleConfig` in the Besicovitch pseudometric
`besicovitchDist`, and `visibleConfig` is generic along `squareFolnerZ2` for a shift-invariant
Borel probability measure `μ` having zero amenable Kolmogorov–Sinai entropy and discrete
spectrum. -/
theorem example_visibleLatticePoints_generic
    (m : MetricSpace (Multiplicative (ℤ × ℤ) → Fin 2))
    (hmet : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace) :
    Tendsto (fun n ↦ @besicovitchDist (Multiplicative (ℤ × ℤ)) (Multiplicative (ℤ × ℤ) → Fin 2)
      m.toPseudoMetricSpace (shiftMulAction (Multiplicative (ℤ × ℤ)) (Fin 2)).toSMul
      squareFolnerZ2 (visibleApproxConfig n) visibleConfig) atTop (𝓝 0) ∧
    ∃ (μ : ProbabilityMeasure (Multiplicative (ℤ × ℤ) → Fin 2))
      (_hμ_inv : @SMulInvariantMeasure (Multiplicative (ℤ × ℤ))
        (Multiplicative (ℤ × ℤ) → Fin 2)
        (shiftMulAction (Multiplicative (ℤ × ℤ)) (Fin 2)).toSMul _
        (μ : Measure (Multiplicative (ℤ × ℤ) → Fin 2))),
      visibleConfig ∈ @Gen (Multiplicative (ℤ × ℤ)) (Multiplicative (ℤ × ℤ) → Fin 2)
        _ _ _
        (@Pi.opensMeasurableSpace (Multiplicative (ℤ × ℤ)) (fun _ ↦ Fin 2)
          Multiplicative.toAdd.injective.countable _ _ _ _)
        (shiftMulAction (Multiplicative (ℤ × ℤ)) (Fin 2))
        squareFolnerZ2 μ ∧
      @amenableKSEntropy (Multiplicative (ℤ × ℤ) → Fin 2) _ (Multiplicative (ℤ × ℤ)) _
        (shiftMulAction (Multiplicative (ℤ × ℤ)) (Fin 2))
        (μ : Measure (Multiplicative (ℤ × ℤ) → Fin 2)) = 0 ∧
      @HasGroupDiscreteSpectrum (Multiplicative (ℤ × ℤ)) _ (Multiplicative (ℤ × ℤ) → Fin 2) _
        (shiftMulAction (Multiplicative (ℤ × ℤ)) (Fin 2))
        (@MeasurableConstSMul.mk (Multiplicative (ℤ × ℤ))
          (Multiplicative (ℤ × ℤ) → Fin 2)
          (shiftMulAction (Multiplicative (ℤ × ℤ)) (Fin 2)).toSMul _
          fun g ↦ Measurable.of_eval fun h ↦ measurable_pi_apply (h * g))
        (μ : Measure (Multiplicative (ℤ × ℤ) → Fin 2)) _ := by
  let _ : Countable (Multiplicative (ℤ × ℤ)) := Multiplicative.toAdd.injective.countable
  have : ∀ n : ℕ, (visiblePeriodSubgroup n).FiniteIndex := visiblePeriodSubgroup_finiteIndex
  exact exists_generic_zeroEntropy_discreteSpectrum_of_dbar_periodic_limit
    m hmet isLeftFolnerSeq_squareFolnerZ2 visiblePeriodSubgroup
    visibleApproxConfig_periodic tendsto_dbarSeqDist_visibleApproxConfig

end ExampleVisibleLattice

end Papers.arxiv_2510_26572
