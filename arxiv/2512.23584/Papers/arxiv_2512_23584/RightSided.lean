module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chandra, Syed Abbas, "Set-Valued
   Riemann-Liouville integral and some Regular Selections", arXiv:2512.23584 (v2),
   https://arxiv.org/abs/2512.23584. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Papers.arxiv_2512_23584.Preliminaries
public import Papers.arxiv_2512_23584.MeasurableSelections
public import Papers.arxiv_2512_23584.BasicProperties
public import Papers.arxiv_2512_23584.VariationAndLipschitz
public import Papers.arxiv_2512_23584.RegularSelections

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Right-Sided Set-Valued Riemann–Liouville Integral and Regular Selections

Formalizes **Remark 3.10** (`New_Arxiv_Version.tex:883-896`) of Subhash Chandra and Syed Abbas,
*Set-Valued Riemann-Liouville integral and some Regular Selections* (`arXiv:2512.23584v2`),
under standard Lean axioms: `RightRLIntegrable`, `rightRLIntegral`, `setValuedRightRLIntegral`,
reflection invariance under $s \mapsto a + b - s$ (`measurePreserving_reflect`,
`rightRLIntegrable_iff_left_comp_sub`, `rightRLIntegral_eq_left_comp_sub`,
`setValuedRightRLIntegral_eq_left_comp_sub`, `boundedVariationOn_reflect_iff`), right-sided
Theorems 3.1–3.7, Remark 3.8, and Theorem 3.9(a)–(c), extremal selections
`extremalRightLowerSelection` / `extremalRightUpperSelection`, and `nonvacuity_right_sided`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23584

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Right-Sided Scalar and Set-Valued Riemann–Liouville Operators -/

/-- Right-sided Riemann–Liouville integrability predicate of order $\rho$ at $u$ with upper
endpoint $b$. -/
def RightRLIntegrable (ρ b : ℝ) (f : ℝ → ℝ) (u : ℝ) : Prop :=
  IntegrableOn (fun t ↦ ((t - u) ^ (ρ - 1) / Real.Gamma ρ) * f t) (Ioo u b)

lemma rightRLIntegrable_def (ρ b : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    RightRLIntegrable ρ b f u =
      IntegrableOn (fun t ↦ ((t - u) ^ (ρ - 1) / Real.Gamma ρ) * f t) (Ioo u b) := by rfl

@[simp]
theorem rightRLIntegrable_iff {ρ b : ℝ} {f : ℝ → ℝ} {u : ℝ} :
    RightRLIntegrable ρ b f u ↔
      IntegrableOn (fun t ↦ ((t - u) ^ (ρ - 1) / Real.Gamma ρ) * f t) (Ioo u b) := by rfl

/-- Right-sided Riemann–Liouville fractional integral
$(J_{b^-}^\rho f)(u) = \int_{(u, b)} \frac{(t - u)^{\rho - 1}}{\Gamma(\rho)} f(t)\,\mathrm{d}t$. -/
def rightRLIntegral (ρ b : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in Ioo u b, ((t - u) ^ (ρ - 1) / Real.Gamma ρ) * f t

lemma rightRLIntegral_def (ρ b : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    rightRLIntegral ρ b f u = ∫ t in Ioo u b, ((t - u) ^ (ρ - 1) / Real.Gamma ρ) * f t := by rfl

/-- Remark 3.10: set-valued right-sided Riemann–Liouville fractional integral
$\mathfrak{J}_b^\rho F(u)$ over almost-everywhere integrable selections of $F$ on $[a, b]$. -/
def setValuedRightRLIntegral (ρ a b : ℝ) (F : ℝ → Set ℝ) (u : ℝ) : Set ℝ :=
  {y : ℝ | ∃ f : ℝ → ℝ, IsIntegrableAESelectionOn F f a b ∧
    RightRLIntegrable ρ b f u ∧ rightRLIntegral ρ b f u = y}

lemma setValuedRightRLIntegral_def (ρ a b : ℝ) (F : ℝ → Set ℝ) (u : ℝ) :
    setValuedRightRLIntegral ρ a b F u =
      {y : ℝ | ∃ f : ℝ → ℝ, IsIntegrableAESelectionOn F f a b ∧
        RightRLIntegrable ρ b f u ∧ rightRLIntegral ρ b f u = y} := by rfl

@[simp]
theorem mem_setValuedRightRLIntegral_iff {ρ a b : ℝ} {F : ℝ → Set ℝ} {u y : ℝ} :
    y ∈ setValuedRightRLIntegral ρ a b F u ↔
      ∃ f : ℝ → ℝ, IsIntegrableAESelectionOn F f a b ∧
        RightRLIntegrable ρ b f u ∧ rightRLIntegral ρ b f u = y := by rfl

/-! ### Reflection Lemmas under $s \mapsto a + b - s$ -/

/-- The interval $[a, b]$ is invariant under $s \mapsto a + b - s$. -/
theorem reflectMap_mem_Icc_iff {a b s : ℝ} : a + b - s ∈ Icc a b ↔ s ∈ Icc a b :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma reflectMap_preimage_Icc (a b : ℝ) :
    (fun s : ℝ ↦ a + b - s) ⁻¹' Icc a b = Icc a b := by ext s; exact reflectMap_mem_Icc_iff

private lemma reflectMap_preimage_Ioo (a b u : ℝ) :
    (fun s : ℝ ↦ a + b - s) ⁻¹' Ioo u b = Ioo a (a + b - u) := by
  ext s; simp only [mem_preimage, mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma reflect_sub_abs (a b u v : ℝ) : |(a + b - u) - (a + b - v)| = |u - v| := by
  rw [show (a + b - u) - (a + b - v) = -(u - v) by ring, abs_neg]

private lemma reflect_Icc {a b : ℝ} {F : ℝ → Set ℝ} {P : Set ℝ → Prop}
    (h : ∀ t ∈ Icc a b, P (F t)) : ∀ s ∈ Icc a b, P (F (a + b - s)) :=
  fun _ hs ↦ h _ (reflectMap_mem_Icc_iff.mpr hs)

private lemma abs_le_reflect {a b M : ℝ} {F : ℝ → Set ℝ}
    (h : ∀ t ∈ Icc a b, ∀ x ∈ F t, |x| ≤ M) : ∀ s ∈ Icc a b, ∀ x ∈ F (a + b - s), |x| ≤ M :=
  fun _ hs ↦ h _ (reflectMap_mem_Icc_iff.mpr hs)

/-- Lebesgue measure on $\mathbb{R}$ is preserved by $s \mapsto a + b - s$. -/
theorem measurePreserving_reflect (a b : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ a + b - s) volume volume :=
  MeasureTheory.Measure.measurePreserving_sub_left volume (a + b)

private lemma measurePreserving_reflect_Icc (a b : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ a + b - s)
      (volume.restrict (Icc a b)) (volume.restrict (Icc a b)) := by
  simpa only [reflectMap_preimage_Icc] using (measurePreserving_reflect a b).restrict_preimage_emb
    (measurableEmbedding_subLeft (a + b)) (Icc a b)

/-- Integrability on $[a, b]$ is invariant under $s \mapsto a + b - s$. -/
theorem integrableOn_reflect_iff {a b : ℝ} {f : ℝ → ℝ} :
    IntegrableOn (fun s ↦ f (a + b - s)) (Icc a b) volume ↔ IntegrableOn f (Icc a b) volume := by
  simpa only [reflectMap_preimage_Icc, Function.comp_def] using
    (measurePreserving_reflect a b).integrableOn_comp_preimage
      (measurableEmbedding_subLeft (a + b)) (f := f) (s := Icc a b)

/-- Reflection symmetry for right-sided RL integrability via $s \mapsto a + b - s$. -/
theorem rightRLIntegrable_iff_left_comp_sub (ρ a b : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    RightRLIntegrable ρ b f u ↔
      RiemannLiouvilleIntegrable ρ a (fun s ↦ f (a + b - s)) (a + b - u) := by
  rw [rightRLIntegrable_iff, riemannLiouvilleIntegrable_iff]
  have h := (measurePreserving_reflect a b).integrableOn_comp_preimage
    (measurableEmbedding_subLeft (a + b))
    (f := fun t ↦ ((t - u) ^ (ρ - 1) / Real.Gamma ρ) * f t) (s := Ioo u b)
  rw [reflectMap_preimage_Ioo] at h
  refine h.symm.trans ?_
  simp only [Function.comp_def, smul_eq_mul, sub_right_comm]

/-- Reflection symmetry for `rightRLIntegral` via $s \mapsto a + b - s$. -/
theorem rightRLIntegral_eq_left_comp_sub (ρ a b : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    rightRLIntegral ρ b f u =
      riemannLiouvilleIntegral ρ a (fun s ↦ f (a + b - s)) (a + b - u) := by
  rw [rightRLIntegral_def, riemannLiouvilleIntegral_def]
  have h := (measurePreserving_reflect a b).setIntegral_preimage_emb
    (measurableEmbedding_subLeft (a + b))
    (fun t ↦ ((t - u) ^ (ρ - 1) / Real.Gamma ρ) * f t) (Ioo u b)
  rw [reflectMap_preimage_Ioo] at h; rw [← h]
  simp only [smul_eq_mul, sub_right_comm]

/-- Almost-everywhere integrable selections on $[a, b]$ are preserved by $s \mapsto a + b - s$. -/
theorem isIntegrableAESelectionOn_reflect_iff {F : ℝ → Set ℝ} {f : ℝ → ℝ} {a b : ℝ} :
    IsIntegrableAESelectionOn (fun s ↦ F (a + b - s)) (fun s ↦ f (a + b - s)) a b ↔
      IsIntegrableAESelectionOn F f a b := by
  rw [isIntegrableAESelectionOn_iff, isIntegrableAESelectionOn_iff, integrableOn_reflect_iff]
  refine and_congr_right fun _ ↦ ?_
  have hmp := measurePreserving_reflect_Icc a b
  exact ⟨fun h ↦ (hmp.quasiMeasurePreserving.ae h).mono fun t ht ↦ by
    simpa only [sub_sub_cancel] using ht, hmp.quasiMeasurePreserving.ae⟩

private lemma isIntegrableSelectionOn_reflect_iff {F : ℝ → Set ℝ} {f : ℝ → ℝ} {a b : ℝ} :
    IsIntegrableSelectionOn (Icc a b) volume (fun s ↦ F (a + b - s)) (fun s ↦ f (a + b - s)) ↔
      IsIntegrableSelectionOn (Icc a b) volume F f := by
  refine and_congr integrableOn_reflect_iff ⟨fun h t ht ↦ ?_, fun h s hs ↦ ?_⟩
  · simpa only [sub_sub_cancel] using h (a + b - t) (reflectMap_mem_Icc_iff.mpr ht)
  · exact h (a + b - s) (reflectMap_mem_Icc_iff.mpr hs)

/-- Reflection identity:
$\mathfrak{J}_b^\rho F(u) = {}_a\mathfrak{J}^\rho (s \mapsto F(a + b - s))(a + b - u)$. -/
theorem setValuedRightRLIntegral_eq_left_comp_sub (ρ a b : ℝ) (F : ℝ → Set ℝ) (u : ℝ) :
    setValuedRightRLIntegral ρ a b F u =
      setValuedRLIntegral ρ a b (fun s ↦ F (a + b - s)) (a + b - u) := by
  ext y; rw [mem_setValuedRightRLIntegral_iff, mem_setValuedRLIntegral_iff]
  refine ⟨fun ⟨f, hs, hr, hy⟩ ↦ ⟨fun s ↦ f (a + b - s),
    isIntegrableAESelectionOn_reflect_iff.mpr hs,
    (rightRLIntegrable_iff_left_comp_sub ρ a b f u).mp hr,
    hy ▸ (rightRLIntegral_eq_left_comp_sub ρ a b f u).symm⟩, fun ⟨g, hg_sel, hg_rl, hy⟩ ↦ ?_⟩
  have hc : (fun s ↦ g (a + b - (a + b - s))) = g := funext fun s ↦ congrArg g (sub_sub_cancel _ _)
  exact ⟨fun t ↦ g (a + b - t), isIntegrableAESelectionOn_reflect_iff.mp (by rw [hc]; exact hg_sel),
    (rightRLIntegrable_iff_left_comp_sub ρ a b _ u).mpr (by rw [hc]; exact hg_rl),
    by rw [rightRLIntegral_eq_left_comp_sub ρ a b _ u, hc, hy]⟩

private lemma comp_reflect (ρ a b : ℝ) (F : ℝ → Set ℝ) :
    (fun v ↦ setValuedRightRLIntegral ρ a b F (a + b - v)) =
      setValuedRLIntegral ρ a b (fun s ↦ F (a + b - s)) := by
  funext v; rw [setValuedRightRLIntegral_eq_left_comp_sub, sub_sub_cancel]

private lemma low_reflect (F : ℝ → Set ℝ) (a b : ℝ) :
    lowerEnvelope (fun t ↦ F (a + b - t)) = fun s ↦ lowerEnvelope F (a + b - s) := by
  funext s; simp only [lowerEnvelope_def]

private lemma upp_reflect (F : ℝ → Set ℝ) (a b : ℝ) :
    upperEnvelope (fun t ↦ F (a + b - t)) = fun s ↦ upperEnvelope F (a + b - s) := by
  funext s; simp only [upperEnvelope_def]

/-- Pointwise-selection characterization of `setValuedRightRLIntegral` on $[a, b]$. -/
theorem setValuedRightRLIntegral_eq_pointwise {ρ a b u : ℝ} {F : ℝ → Set ℝ}
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty) :
    setValuedRightRLIntegral ρ a b F u =
      {y : ℝ | ∃ g : ℝ → ℝ, IsIntegrableSelectionOn (Icc a b) volume F g ∧
        RightRLIntegrable ρ b g u ∧ rightRLIntegral ρ b g u = y} := by
  rw [setValuedRightRLIntegral_eq_left_comp_sub, setValuedRLIntegral_eq_pointwise (reflect_Icc hne)]
  ext y
  change (∃ g : ℝ → ℝ, IsIntegrableSelectionOn (Icc a b) volume (fun s ↦ F (a + b - s)) g ∧
      RiemannLiouvilleIntegrable ρ a g (a + b - u) ∧
      riemannLiouvilleIntegral ρ a g (a + b - u) = y) ↔ _
  refine ⟨fun ⟨g, hg_sel, hg_rl, hy⟩ ↦ ?_, fun ⟨g, hg, hr, hy⟩ ↦ ⟨fun s ↦ g (a + b - s),
    isIntegrableSelectionOn_reflect_iff.mpr hg,
    (rightRLIntegrable_iff_left_comp_sub ρ a b g u).mp hr,
    hy ▸ (rightRLIntegral_eq_left_comp_sub ρ a b g u).symm⟩⟩
  have hc : (fun s ↦ g (a + b - (a + b - s))) = g := funext fun s ↦ congrArg g (sub_sub_cancel _ _)
  exact ⟨fun t ↦ g (a + b - t), isIntegrableSelectionOn_reflect_iff.mp (by rw [hc]; exact hg_sel),
    (rightRLIntegrable_iff_left_comp_sub ρ a b _ u).mpr (by rw [hc]; exact hg_rl),
    by rw [rightRLIntegral_eq_left_comp_sub ρ a b _ u, hc, hy]⟩

/-- When $F$ has an integrable selection on $[a, b]$, $\mathfrak{J}_b^\rho F(b) = \{0\}$. -/
theorem setValuedRightRLIntegral_self_eq_singleton_zero {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hF : ∃ f : ℝ → ℝ, IsIntegrableAESelectionOn F f a b) :
    setValuedRightRLIntegral ρ a b F b = {0} := by
  obtain ⟨f, hf⟩ := hF
  rw [setValuedRightRLIntegral_eq_left_comp_sub, show a + b - b = a by ring]
  exact setValuedRLIntegral_self_eq_singleton_zero
    ⟨fun s ↦ f (a + b - s), isIntegrableAESelectionOn_reflect_iff.mpr hf⟩

/-- Borel measurability on $[a, b]$ is invariant under $s \mapsto a + b - s$. -/
theorem isBorelSetValuedOn_reflect_iff {F : ℝ → Set ℝ} {a b : ℝ} :
    IsBorelSetValuedOn (fun s ↦ F (a + b - s)) a b ↔ IsBorelSetValuedOn F a b := by
  have hfwd (G : ℝ → Set ℝ) (hG : IsBorelSetValuedOn G a b) :
      IsBorelSetValuedOn (fun s ↦ G (a + b - s)) a b := by
    have hpre : (fun p : ℝ × ℝ ↦ (a + b - p.1, p.2)) ⁻¹' setValuedGraphOn G a b =
        setValuedGraphOn (fun s ↦ G (a + b - s)) a b := by
      ext ⟨s, y⟩; simp only [mem_preimage, mem_setValuedGraphOn_iff, reflectMap_mem_Icc_iff]
    rw [isBorelSetValuedOn_iff, ← hpre]
    exact (isBorelSetValuedOn_iff.mp hG).preimage
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  exact ⟨fun h ↦ by simpa only [sub_sub_cancel] using hfwd _ h, hfwd F⟩

/-- Boundedness on $[a, b]$ is invariant under $s \mapsto a + b - s$. -/
theorem isBoundedSetValuedOn_reflect_iff {F : ℝ → Set ℝ} {a b : ℝ} :
    IsBoundedSetValuedOn (fun s ↦ F (a + b - s)) a b ↔ IsBoundedSetValuedOn F a b := by
  rw [isBoundedSetValuedOn_iff, isBoundedSetValuedOn_iff]
  have heq : (⨆ s ∈ Icc a b, hausdorffEDist (F (a + b - s)) {0}) =
      ⨆ t ∈ Icc a b, hausdorffEDist (F t) {0} := by
    refine le_antisymm (iSup₂_le fun s hs ↦ le_iSup₂ (f := fun t _ ↦ hausdorffEDist (F t) {0})
      (a + b - s) (reflectMap_mem_Icc_iff.mpr hs)) (iSup₂_le fun t ht ↦ ?_)
    have h := le_iSup₂ (f := fun s _ ↦ hausdorffEDist (F (a + b - s)) {0})
      (a + b - t) (reflectMap_mem_Icc_iff.mpr ht)
    rwa [sub_sub_cancel] at h
  rw [heq]

/-- Integrable boundedness on $[a, b]$ is invariant under $s \mapsto a + b - s$. -/
theorem isIntegrablyBoundedOn_reflect_iff {F : ℝ → Set ℝ} {a b : ℝ} :
    IsIntegrablyBoundedOn (fun s ↦ F (a + b - s)) a b ↔ IsIntegrablyBoundedOn F a b := by
  rw [isIntegrablyBoundedOn_iff, isIntegrablyBoundedOn_iff]
  refine ⟨fun ⟨h, hi, hb⟩ ↦ ⟨fun t ↦ h (a + b - t), integrableOn_reflect_iff.mpr hi,
      fun t ht x hx ↦ ?_⟩,
    fun ⟨h, hi, hb⟩ ↦ ⟨fun s ↦ h (a + b - s), integrableOn_reflect_iff.mpr hi,
      fun s hs x hx ↦ hb (a + b - s) (reflectMap_mem_Icc_iff.mpr hs) x hx⟩⟩
  have hm := hb (a + b - t) (reflectMap_mem_Icc_iff.mpr ht) x
  rw [sub_sub_cancel] at hm; exact hm hx

/-- Hausdorff continuity on $[a, b]$ is invariant under $s \mapsto a + b - s$. -/
theorem isHausdorffContinuousOn_reflect_iff {F : ℝ → Set ℝ} {a b : ℝ} :
    IsHausdorffContinuousOn (fun s ↦ F (a + b - s)) a b ↔ IsHausdorffContinuousOn F a b := by
  have hfwd (G : ℝ → Set ℝ) (hG : IsHausdorffContinuousOn G a b) :
      IsHausdorffContinuousOn (fun s ↦ G (a + b - s)) a b := by
    rw [isHausdorffContinuousOn_iff] at hG ⊢; intro u₀ hu₀
    rw [isHausdorffContinuousAtOn_iff_eps_delta]; intro ε hε
    obtain ⟨δ, hδ, hGδ⟩ :=
      isHausdorffContinuousAtOn_iff_eps_delta.mp (hG _ (reflectMap_mem_Icc_iff.mpr hu₀)) ε hε
    exact ⟨δ, hδ, fun u hu hd ↦ hGδ (a + b - u) (reflectMap_mem_Icc_iff.mpr hu)
      (by rwa [reflect_sub_abs])⟩
  exact ⟨fun h ↦ by simpa only [sub_sub_cancel] using hfwd _ h, hfwd F⟩

private lemma iSup_monotone_Icc_sum_le (a b : ℝ) (d : ℝ → ℝ → ℝ≥0∞) (hd : ∀ x y, d x y = d y x) :
    (⨆ p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc a b },
        ∑ i ∈ Finset.range p.1, d (p.2.1 (i + 1)) (p.2.1 i)) ≤
      ⨆ p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc a b },
        ∑ i ∈ Finset.range p.1, d (a + b - p.2.1 (i + 1)) (a + b - p.2.1 i) := by
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  let v : ℕ → ℝ := fun i ↦ if i ≤ n then a + b - u (n - i) else a + b - u 0
  have hv_mono : Monotone v := fun i j hij ↦ by
    dsimp only [v]; split_ifs with hi hj hj
    · exact sub_le_sub_left (hu_mono (Nat.sub_le_sub_left hij n)) _
    · exact sub_le_sub_left (hu_mono (Nat.zero_le _)) _
    all_goals first | omega | exact le_rfl
  have hv_mem : ∀ i, v i ∈ Icc a b := fun i ↦ by
    dsimp only [v]; split_ifs <;> exact reflectMap_mem_Icc_iff.mpr (hu_mem _)
  have hsum_eq : (∑ i ∈ Finset.range n, d (u (i + 1)) (u i)) =
      ∑ i ∈ Finset.range n, d (a + b - v (i + 1)) (a + b - v i) := by
    rw [← Finset.sum_range_reflect (fun j ↦ d (u (j + 1)) (u j)) n]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    dsimp only [v]; split_ifs <;> try omega
    rw [show n - 1 - i + 1 = n - i by omega, show n - 1 - i = n - (i + 1) by omega, hd,
      sub_sub_cancel, sub_sub_cancel]
  rw [hsum_eq]
  exact le_iSup (fun p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc a b } ↦
    ∑ i ∈ Finset.range p.1, d (a + b - p.2.1 (i + 1)) (a + b - p.2.1 i)) ⟨n, v, hv_mono, hv_mem⟩

private lemma iSup_monotone_Icc_sum_reflect (a b : ℝ) (d : ℝ → ℝ → ℝ≥0∞)
    (hd : ∀ x y, d x y = d y x) :
    (⨆ p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc a b },
        ∑ i ∈ Finset.range p.1, d (a + b - p.2.1 (i + 1)) (a + b - p.2.1 i)) =
      ⨆ p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc a b },
        ∑ i ∈ Finset.range p.1, d (p.2.1 (i + 1)) (p.2.1 i) :=
  le_antisymm (by simpa only [sub_sub_cancel] using
    iSup_monotone_Icc_sum_le a b (fun x y ↦ d (a + b - x) (a + b - y)) (fun _ _ ↦ hd _ _))
    (iSup_monotone_Icc_sum_le a b d hd)

/-- Set-valued total variation on $[a, b]$ is preserved by $t \mapsto a + b - t$. -/
theorem setValuedEVariationOn_reflect (a b : ℝ) (G : ℝ → Set ℝ) :
    setValuedEVariationOn (fun t ↦ G (a + b - t)) (Icc a b) =
      setValuedEVariationOn G (Icc a b) := by
  rw [setValuedEVariationOn_def, setValuedEVariationOn_def]
  exact iSup_monotone_Icc_sum_reflect a b (fun x y ↦ hausdorffEDist (G x) (G y))
    (fun _ _ ↦ hausdorffEDist_comm)

/-- Hausdorff bounded variation on $[a, b]$ is invariant under $s \mapsto a + b - s$. -/
theorem isHausdorffBoundedVariationOn_reflect_iff {F : ℝ → Set ℝ} {a b : ℝ} :
    IsHausdorffBoundedVariationOn (fun s ↦ F (a + b - s)) a b ↔
      IsHausdorffBoundedVariationOn F a b := by
  rw [isHausdorffBoundedVariationOn_iff, isHausdorffBoundedVariationOn_iff,
    setValuedEVariationOn_reflect]

/-- Hausdorff $L$-Lipschitz continuity on $[a, b]$ is invariant under $s \mapsto a + b - s$. -/
theorem isHausdorffLipschitzWithOn_reflect_iff {L a b : ℝ} {F : ℝ → Set ℝ} :
    IsHausdorffLipschitzWithOn L (fun s ↦ F (a + b - s)) a b ↔
      IsHausdorffLipschitzWithOn L F a b := by
  rw [isHausdorffLipschitzWithOn_iff, isHausdorffLipschitzWithOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u hu v hv ↦ ?_, fun h u hu v hv ↦ ?_⟩
  · simpa only [sub_sub_cancel, reflect_sub_abs] using
      h _ (reflectMap_mem_Icc_iff.mpr hu) _ (reflectMap_mem_Icc_iff.mpr hv)
  · have h1 := h _ (reflectMap_mem_Icc_iff.mpr hu) _ (reflectMap_mem_Icc_iff.mpr hv)
    rwa [reflect_sub_abs] at h1

/-- Hausdorff Lipschitz continuity on $[a, b]$ is invariant under $s \mapsto a + b - s$. -/
theorem isHausdorffLipschitzOn_reflect_iff {F : ℝ → Set ℝ} {a b : ℝ} :
    IsHausdorffLipschitzOn (fun s ↦ F (a + b - s)) a b ↔ IsHausdorffLipschitzOn F a b := by
  rw [isHausdorffLipschitzOn_iff, isHausdorffLipschitzOn_iff]
  exact exists_congr fun _ ↦ isHausdorffLipschitzWithOn_reflect_iff

/-- Scalar continuity on $[a, b]$ is invariant under $u \mapsto a + b - u$. -/
theorem continuousOn_reflect_iff {a b : ℝ} {g : ℝ → ℝ} :
    ContinuousOn (fun u ↦ g (a + b - u)) (Icc a b) ↔ ContinuousOn g (Icc a b) := by
  have hfwd (h : ℝ → ℝ) (hh : ContinuousOn h (Icc a b)) :
      ContinuousOn (fun u ↦ h (a + b - u)) (Icc a b) :=
    hh.comp (continuous_const.sub continuous_id).continuousOn fun _ hu ↦
      reflectMap_mem_Icc_iff.mpr hu
  exact ⟨fun h ↦ by simpa only [sub_sub_cancel] using hfwd _ h, hfwd g⟩

/-- Scalar total variation on $[a, b]$ is preserved by $u \mapsto a + b - u$. -/
theorem eVariationOn_reflect (a b : ℝ) (g : ℝ → ℝ) :
    eVariationOn (fun u ↦ g (a + b - u)) (Icc a b) = eVariationOn g (Icc a b) := by
  rw [eVariationOn, eVariationOn]
  exact iSup_monotone_Icc_sum_reflect a b (fun x y ↦ edist (g x) (g y)) (fun _ _ ↦ edist_comm _ _)

/-- Scalar bounded variation on $[a, b]$ is invariant under $u \mapsto a + b - u$. -/
theorem boundedVariationOn_reflect_iff {a b : ℝ} {g : ℝ → ℝ} :
    BoundedVariationOn (fun u ↦ g (a + b - u)) (Icc a b) ↔ BoundedVariationOn g (Icc a b) :=
  by rw [BoundedVariationOn, BoundedVariationOn, eVariationOn_reflect]

/-- Scalar Lipschitz bounds on $[a, b]$ are invariant under $u \mapsto a + b - u$. -/
theorem lipschitz_reflect_iff {a b L : ℝ} {g : ℝ → ℝ} :
    (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |g (a + b - u) - g (a + b - v)| ≤ L * |u - v|) ↔
      (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |g u - g v| ≤ L * |u - v|) := by
  constructor <;> intro h u hu v hv
  · simpa only [sub_sub_cancel, reflect_sub_abs] using
      h _ (reflectMap_mem_Icc_iff.mpr hu) _ (reflectMap_mem_Icc_iff.mpr hv)
  · have h1 := h _ (reflectMap_mem_Icc_iff.mpr hu) _ (reflectMap_mem_Icc_iff.mpr hv)
    rwa [reflect_sub_abs] at h1

/-- Interval representation for bounded $F$ and $\rho > 0$. -/
theorem setValuedRightRLIntegral_eq_Icc_of_isBoundedSetValuedOn
    {ρ a b u : ℝ} {F : ℝ → Set ℝ} (hρ : 0 < ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hbdd : IsBoundedSetValuedOn F a b) :
    setValuedRightRLIntegral ρ a b F u =
      Icc (rightRLIntegral ρ b (lowerEnvelope F) u) (rightRLIntegral ρ b (upperEnvelope F) u) := by
  rw [setValuedRightRLIntegral_eq_left_comp_sub, setValuedRLIntegral_eq_Icc_of_isBoundedSetValuedOn
      hρ (reflectMap_mem_Icc_iff.mpr hu) (reflect_Icc hne) (reflect_Icc hcomp)
      (isBorelSetValuedOn_reflect_iff.mpr hB) (isBoundedSetValuedOn_reflect_iff.mpr hbdd),
    rightRLIntegral_eq_left_comp_sub ρ a b (lowerEnvelope F) u,
    rightRLIntegral_eq_left_comp_sub ρ a b (upperEnvelope F) u, low_reflect, upp_reflect]

/-- Interval representation for integrably bounded $F$ and $\rho \ge 1$. -/
theorem setValuedRightRLIntegral_eq_Icc_of_one_le
    {ρ a b u : ℝ} {F : ℝ → Set ℝ} (hρ : 1 ≤ ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hIB : IsIntegrablyBoundedOn F a b) :
    setValuedRightRLIntegral ρ a b F u =
      Icc (rightRLIntegral ρ b (lowerEnvelope F) u) (rightRLIntegral ρ b (upperEnvelope F) u) := by
  rw [setValuedRightRLIntegral_eq_left_comp_sub, setValuedRLIntegral_eq_Icc_of_one_le
      hρ (reflectMap_mem_Icc_iff.mpr hu) (reflect_Icc hne) (reflect_Icc hcomp)
      (isBorelSetValuedOn_reflect_iff.mpr hB) (isIntegrablyBoundedOn_reflect_iff.mpr hIB),
    rightRLIntegral_eq_left_comp_sub ρ a b (lowerEnvelope F) u,
    rightRLIntegral_eq_left_comp_sub ρ a b (upperEnvelope F) u, low_reflect, upp_reflect]

/-! ### Right-Sided Versions of Theorems 3.1–3.7 and Remark 3.8 -/

private lemma pt_right {ρ a b : ℝ} {F : ℝ → Set ℝ} {P : Set ℝ → Prop}
    (h : ∀ s ∈ Icc a b, P (setValuedRLIntegral ρ a b (fun t ↦ F (a + b - t)) s)) :
    ∀ u ∈ Icc a b, P (setValuedRightRLIntegral ρ a b F u) := fun u hu ↦ by
  rw [setValuedRightRLIntegral_eq_left_comp_sub]; exact h _ (reflectMap_mem_Icc_iff.mpr hu)

/-- Right-sided Theorem 3.1: convexity of $\mathfrak{J}_b^\rho F(u)$. -/
theorem convex_setValuedRightRLIntegral {ρ a b u : ℝ} {F : ℝ → Set ℝ}
    (hconv : ∀ t ∈ Icc a b, Convex ℝ (F t)) : Convex ℝ (setValuedRightRLIntegral ρ a b F u) := by
  rw [setValuedRightRLIntegral_eq_left_comp_sub]
  exact convex_setValuedRLIntegral (reflect_Icc hconv)

/-- Right-sided Theorem 3.2: nonemptiness for bounded Borel-measurable $F$ and $\rho > 0$. -/
theorem nonempty_setValuedRightRLIntegral_of_isBoundedSetValuedOn
    {ρ a b u : ℝ} {F : ℝ → Set ℝ} (hρ : 0 < ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hB : IsBorelSetValuedOn F a b)
    (hbdd : IsBoundedSetValuedOn F a b) : (setValuedRightRLIntegral ρ a b F u).Nonempty := by
  rw [setValuedRightRLIntegral_eq_left_comp_sub]
  exact nonempty_setValuedRLIntegral_of_isBoundedSetValuedOn hρ (reflectMap_mem_Icc_iff.mpr hu)
    (reflect_Icc hne) (isBorelSetValuedOn_reflect_iff.mpr hB)
    (isBoundedSetValuedOn_reflect_iff.mpr hbdd)

/-- Right-sided Theorem 3.2 ($\rho \ge 1$): nonemptiness for integrably bounded $F$. -/
theorem nonempty_setValuedRightRLIntegral_of_one_le
    {ρ a b u : ℝ} {F : ℝ → Set ℝ} (hρ : 1 ≤ ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b) : (setValuedRightRLIntegral ρ a b F u).Nonempty := by
  rw [setValuedRightRLIntegral_eq_left_comp_sub]
  exact nonempty_setValuedRLIntegral_of_one_le hρ (reflectMap_mem_Icc_iff.mpr hu)
    (reflect_Icc hne) (isBorelSetValuedOn_reflect_iff.mpr hB)
    (isIntegrablyBoundedOn_reflect_iff.mpr hIB)

/-- Right-sided Theorem 3.3 quantitative bound. -/
theorem hausdorffDist_setValuedRightRLIntegral_singleton_zero_le
    {ρ a b u M : ℝ} {F : ℝ → Set ℝ} (hρ : 0 < ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hB : IsBorelSetValuedOn F a b)
    (hM_nn : 0 ≤ M) (hM : ∀ t ∈ Icc a b, ∀ x ∈ F t, |x| ≤ M) :
    hausdorffDist (setValuedRightRLIntegral ρ a b F u) {0} ≤
      (M / Real.Gamma ρ) * ((b - a) ^ ρ / ρ) := by
  rw [setValuedRightRLIntegral_eq_left_comp_sub]
  exact hausdorffDist_setValuedRLIntegral_singleton_zero_le hρ (reflectMap_mem_Icc_iff.mpr hu)
    (reflect_Icc hne) (isBorelSetValuedOn_reflect_iff.mpr hB) hM_nn (abs_le_reflect hM)

/-- Right-sided Theorem 3.3: boundedness of $u \mapsto \mathfrak{J}_b^\rho F(u)$ on $[a, b]$. -/
theorem isBoundedSetValuedOn_setValuedRightRLIntegral {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 0 < ρ) (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hIB : IsIntegrablyBoundedOn F a b)
    (hbdd : IsBoundedSetValuedOn F a b) :
    IsBoundedSetValuedOn (setValuedRightRLIntegral ρ a b F) a b := by
  rw [← isBoundedSetValuedOn_reflect_iff, comp_reflect]
  exact isBoundedSetValuedOn_setValuedRLIntegral hρ (reflect_Icc hne) (reflect_Icc hcomp)
    (isBorelSetValuedOn_reflect_iff.mpr hB) (isIntegrablyBoundedOn_reflect_iff.mpr hIB)
    (isBoundedSetValuedOn_reflect_iff.mpr hbdd)

/-- Right-sided Theorem 3.4 ($\rho > 0$, bounded $F$): compactness and Hausdorff continuity. -/
theorem theorem_conti_right_of_isBoundedSetValuedOn {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 0 < ρ) (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hbdd : IsBoundedSetValuedOn F a b) :
    (∀ u ∈ Icc a b, (setValuedRightRLIntegral ρ a b F u).Nonempty) ∧
    (∀ u ∈ Icc a b, IsCompact (setValuedRightRLIntegral ρ a b F u)) ∧
    IsHausdorffContinuousOn (setValuedRightRLIntegral ρ a b F) a b := by
  obtain ⟨h1, h2, h3⟩ :=
    theorem_conti_of_isBoundedSetValuedOn hρ (reflect_Icc hne) (reflect_Icc hcomp)
    (isBorelSetValuedOn_reflect_iff.mpr hB) (isBoundedSetValuedOn_reflect_iff.mpr hbdd)
  exact ⟨pt_right h1, pt_right h2, by rwa [← isHausdorffContinuousOn_reflect_iff, comp_reflect]⟩

/-- Right-sided Theorem 3.4 ($\rho \ge 1$, integrably bounded $F$). -/
theorem theorem_conti_right_of_one_le {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 ≤ ρ) (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hIB : IsIntegrablyBoundedOn F a b) :
    (∀ u ∈ Icc a b, (setValuedRightRLIntegral ρ a b F u).Nonempty) ∧
    (∀ u ∈ Icc a b, IsCompact (setValuedRightRLIntegral ρ a b F u)) ∧
    IsHausdorffContinuousOn (setValuedRightRLIntegral ρ a b F) a b := by
  obtain ⟨h1, h2, h3⟩ := theorem_conti_of_one_le hρ (reflect_Icc hne) (reflect_Icc hcomp)
    (isBorelSetValuedOn_reflect_iff.mpr hB) (isIntegrablyBoundedOn_reflect_iff.mpr hIB)
  exact ⟨pt_right h1, pt_right h2, by rwa [← isHausdorffContinuousOn_reflect_iff, comp_reflect]⟩

/-- Explicit total-variation inequality for the right-sided integral when $\rho \ge 1$. -/
theorem setValuedEVariationOn_setValuedRightRLIntegral_le {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 ≤ ρ) (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hIB : IsIntegrablyBoundedOn F a b) :
    setValuedEVariationOn (setValuedRightRLIntegral ρ a b F) (Icc a b) ≤
      eVariationOn (rightRLIntegral ρ b (lowerEnvelope F)) (Icc a b) +
        eVariationOn (rightRLIntegral ρ b (upperEnvelope F)) (Icc a b) := by
  rw [← setValuedEVariationOn_reflect, comp_reflect]
  have h := setValuedEVariationOn_setValuedRLIntegral_le hρ (reflect_Icc hne) (reflect_Icc hcomp)
    (isBorelSetValuedOn_reflect_iff.mpr hB) (isIntegrablyBoundedOn_reflect_iff.mpr hIB)
  have hr (g : ℝ → ℝ) : (fun v ↦ rightRLIntegral ρ b g (a + b - v)) =
      riemannLiouvilleIntegral ρ a (fun s ↦ g (a + b - s)) := funext fun v ↦ by
    rw [rightRLIntegral_eq_left_comp_sub ρ a b g (a + b - v), sub_sub_cancel]
  rwa [← eVariationOn_reflect a b (rightRLIntegral ρ b (lowerEnvelope F)),
    ← eVariationOn_reflect a b (rightRLIntegral ρ b (upperEnvelope F)),
    hr (lowerEnvelope F), hr (upperEnvelope F), ← low_reflect, ← upp_reflect]

/-- Right-sided Theorem 3.5 without convexity ($\rho \ge 1$). -/
theorem theorem_BV_right_without_convexity {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 ≤ ρ) (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hIB : IsIntegrablyBoundedOn F a b)
    (hBV : IsHausdorffBoundedVariationOn F a b) :
    (∀ u ∈ Icc a b, (setValuedRightRLIntegral ρ a b F u).Nonempty) ∧
    (∀ u ∈ Icc a b, IsCompact (setValuedRightRLIntegral ρ a b F u)) ∧
    (∀ u ∈ Icc a b, Convex ℝ (setValuedRightRLIntegral ρ a b F u)) ∧
    IsHausdorffBoundedVariationOn (setValuedRightRLIntegral ρ a b F) a b := by
  obtain ⟨h1, h2, h3, h4⟩ := theorem_BV_without_convexity hρ (reflect_Icc hne) (reflect_Icc hcomp)
    (isBorelSetValuedOn_reflect_iff.mpr hB) (isIntegrablyBoundedOn_reflect_iff.mpr hIB)
    (isHausdorffBoundedVariationOn_reflect_iff.mpr hBV)
  exact ⟨pt_right h1, pt_right h2, pt_right h3,
    by rwa [← isHausdorffBoundedVariationOn_reflect_iff, comp_reflect]⟩

/-- Right-sided Theorem 3.5 ($\rho > 1$): nonempty compact convex values and Hausdorff BV. -/
theorem theorem_BV_right {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 < ρ) (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hconv : ∀ t ∈ Icc a b, Convex ℝ (F t)) (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b) (hBV : IsHausdorffBoundedVariationOn F a b) :
    (∀ u ∈ Icc a b, (setValuedRightRLIntegral ρ a b F u).Nonempty) ∧
    (∀ u ∈ Icc a b, IsCompact (setValuedRightRLIntegral ρ a b F u)) ∧
    (∀ u ∈ Icc a b, Convex ℝ (setValuedRightRLIntegral ρ a b F u)) ∧
    IsHausdorffBoundedVariationOn (setValuedRightRLIntegral ρ a b F) a b := by
  obtain ⟨h1, h2, h3, h4⟩ := theorem_BV hρ (reflect_Icc hne) (reflect_Icc hcomp) (reflect_Icc hconv)
    (isBorelSetValuedOn_reflect_iff.mpr hB) (isIntegrablyBoundedOn_reflect_iff.mpr hIB)
    (isHausdorffBoundedVariationOn_reflect_iff.mpr hBV)
  exact ⟨pt_right h1, pt_right h2, pt_right h3,
    by rwa [← isHausdorffBoundedVariationOn_reflect_iff, comp_reflect]⟩

/-- Quantitative right-sided Hausdorff-Lipschitz bound for $\rho \ge 1$ and $a \le b$. -/
theorem isHausdorffLipschitzWithOn_setValuedRightRLIntegral_of_abs_le
    {ρ a b M : ℝ} {F : ℝ → Set ℝ} (hρ : 1 ≤ ρ) (hab : a ≤ b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hM_nn : 0 ≤ M) (hM : ∀ t ∈ Icc a b, ∀ x ∈ F t, |x| ≤ M) :
    IsHausdorffLipschitzWithOn ((M / Real.Gamma ρ) * (b - a) ^ (ρ - 1))
      (setValuedRightRLIntegral ρ a b F) a b := by
  rw [← isHausdorffLipschitzWithOn_reflect_iff, comp_reflect]
  exact isHausdorffLipschitzWithOn_setValuedRLIntegral_of_abs_le hρ hab (reflect_Icc hne)
    (reflect_Icc hcomp) (isBorelSetValuedOn_reflect_iff.mpr hB) hM_nn (abs_le_reflect hM)

/-- Right-sided Theorem 3.6 ($\rho > 1$): nonempty compact values and Hausdorff Lipschitz. -/
theorem theorem_LP_right {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 < ρ) (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hIB : IsIntegrablyBoundedOn F a b)
    (hLip : IsHausdorffLipschitzOn F a b) :
    (∀ u ∈ Icc a b, (setValuedRightRLIntegral ρ a b F u).Nonempty) ∧
    (∀ u ∈ Icc a b, IsCompact (setValuedRightRLIntegral ρ a b F u)) ∧
    IsHausdorffLipschitzOn (setValuedRightRLIntegral ρ a b F) a b := by
  obtain ⟨h1, h2, h3⟩ := theorem_LP hρ (reflect_Icc hne) (reflect_Icc hcomp)
    (isBorelSetValuedOn_reflect_iff.mpr hB) (isIntegrablyBoundedOn_reflect_iff.mpr hIB)
    (isHausdorffLipschitzOn_reflect_iff.mpr hLip)
  exact ⟨pt_right h1, pt_right h2, by rwa [← isHausdorffLipschitzOn_reflect_iff, comp_reflect]⟩

private lemma sel_right {ρ a b : ℝ} {F : ℝ → Set ℝ} {g₀ : ℝ → ℝ}
    (h : IsSelectionOn (setValuedRLIntegral ρ a b (fun s ↦ F (a + b - s))) g₀ a b) :
    IsSelectionOn (setValuedRightRLIntegral ρ a b F) (fun u ↦ g₀ (a + b - u)) a b :=
  isSelectionOn_iff.mpr fun u hu ↦ by
    rw [setValuedRightRLIntegral_eq_left_comp_sub]
    exact (isSelectionOn_iff.mp h) (a + b - u) (reflectMap_mem_Icc_iff.mpr hu)

/-- Right-sided Theorem 3.7(a): continuous BV selection of $\mathfrak{J}_b^\rho F$. -/
theorem theorem_maintheorem_right_bv {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 < ρ) (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hconv : ∀ t ∈ Icc a b, Convex ℝ (F t)) (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b) (hBV : IsHausdorffBoundedVariationOn F a b) :
    ∃ g : ℝ → ℝ, IsSelectionOn (setValuedRightRLIntegral ρ a b F) g a b ∧
      ContinuousOn g (Icc a b) ∧ BoundedVariationOn g (Icc a b) ∧
      eVariationOn g (Icc a b) ≤
        setValuedEVariationOn (setValuedRightRLIntegral ρ a b F) (Icc a b) := by
  obtain ⟨g₀, h1, h2, h3, h4⟩ := theorem_maintheorem_bv hρ (reflect_Icc hne) (reflect_Icc hcomp)
    (reflect_Icc hconv) (isBorelSetValuedOn_reflect_iff.mpr hB)
    (isIntegrablyBoundedOn_reflect_iff.mpr hIB) (isHausdorffBoundedVariationOn_reflect_iff.mpr hBV)
  exact ⟨fun u ↦ g₀ (a + b - u), sel_right h1, continuousOn_reflect_iff.mpr h2,
    boundedVariationOn_reflect_iff.mpr h3,
    by rwa [eVariationOn_reflect, ← setValuedEVariationOn_reflect, comp_reflect]⟩

/-- Right-sided Remark 3.8: Theorem 3.7(a) holds without convexity of $F(t)$. -/
theorem theorem_maintheorem_right_bv_without_convexity {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 < ρ) (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hIB : IsIntegrablyBoundedOn F a b)
    (hBV : IsHausdorffBoundedVariationOn F a b) :
    ∃ g : ℝ → ℝ, IsSelectionOn (setValuedRightRLIntegral ρ a b F) g a b ∧
      ContinuousOn g (Icc a b) ∧ BoundedVariationOn g (Icc a b) ∧
      eVariationOn g (Icc a b) ≤
        setValuedEVariationOn (setValuedRightRLIntegral ρ a b F) (Icc a b) := by
  obtain ⟨g₀, h1, h2, h3, h4⟩ := theorem_maintheorem_bv_without_convexity hρ (reflect_Icc hne)
    (reflect_Icc hcomp) (isBorelSetValuedOn_reflect_iff.mpr hB)
    (isIntegrablyBoundedOn_reflect_iff.mpr hIB) (isHausdorffBoundedVariationOn_reflect_iff.mpr hBV)
  exact ⟨fun u ↦ g₀ (a + b - u), sel_right h1, continuousOn_reflect_iff.mpr h2,
    boundedVariationOn_reflect_iff.mpr h3,
    by rwa [eVariationOn_reflect, ← setValuedEVariationOn_reflect, comp_reflect]⟩

/-- Right-sided Theorem 3.7(b): Lipschitz selection of $\mathfrak{J}_b^\rho F$. -/
theorem theorem_maintheorem_right_lipschitz {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 < ρ) (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hIB : IsIntegrablyBoundedOn F a b)
    (hLip : IsHausdorffLipschitzOn F a b) :
    ∃ g : ℝ → ℝ, IsSelectionOn (setValuedRightRLIntegral ρ a b F) g a b ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |g u - g v| ≤ L * |u - v|) ∧
      ∀ L : ℝ, IsHausdorffLipschitzWithOn L (setValuedRightRLIntegral ρ a b F) a b →
        ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |g u - g v| ≤ L * |u - v| := by
  obtain ⟨g₀, hs, ⟨L₀, hL₀, hl⟩, hm⟩ := theorem_maintheorem_lipschitz hρ (reflect_Icc hne)
    (reflect_Icc hcomp) (isBorelSetValuedOn_reflect_iff.mpr hB)
    (isIntegrablyBoundedOn_reflect_iff.mpr hIB) (isHausdorffLipschitzOn_reflect_iff.mpr hLip)
  exact ⟨fun u ↦ g₀ (a + b - u), sel_right hs, ⟨L₀, hL₀, lipschitz_reflect_iff.mpr hl⟩,
    fun L hL ↦ lipschitz_reflect_iff.mpr
      (hm L (by rwa [← isHausdorffLipschitzWithOn_reflect_iff, comp_reflect] at hL))⟩

/-! ### Right-Sided Theorem 3.9(a)–(c): Extremal Selections of $\mathfrak{J}_b^\rho F$ -/

/-- Lower extremal selection $g_-(u) := \min(\mathfrak{J}_b^\rho F(u))$. -/
def extremalRightLowerSelection (ρ a b : ℝ) (F : ℝ → Set ℝ) (u : ℝ) : ℝ :=
  lowerEnvelope (setValuedRightRLIntegral ρ a b F) u

lemma extremalRightLowerSelection_def (ρ a b : ℝ) (F : ℝ → Set ℝ) :
    extremalRightLowerSelection ρ a b F = lowerEnvelope (setValuedRightRLIntegral ρ a b F) :=
  by rfl

@[simp] theorem extremalRightLowerSelection_apply (ρ a b : ℝ) (F : ℝ → Set ℝ) (u : ℝ) :
    extremalRightLowerSelection ρ a b F u = lowerEnvelope (setValuedRightRLIntegral ρ a b F) u :=
  by rfl

/-- Upper extremal selection $g_+(u) := \max(\mathfrak{J}_b^\rho F(u))$. -/
def extremalRightUpperSelection (ρ a b : ℝ) (F : ℝ → Set ℝ) (u : ℝ) : ℝ :=
  upperEnvelope (setValuedRightRLIntegral ρ a b F) u

lemma extremalRightUpperSelection_def (ρ a b : ℝ) (F : ℝ → Set ℝ) :
    extremalRightUpperSelection ρ a b F = upperEnvelope (setValuedRightRLIntegral ρ a b F) :=
  by rfl

@[simp] theorem extremalRightUpperSelection_apply (ρ a b : ℝ) (F : ℝ → Set ℝ) (u : ℝ) :
    extremalRightUpperSelection ρ a b F u = upperEnvelope (setValuedRightRLIntegral ρ a b F) u :=
  by rfl

private lemma extLow_reflect (ρ a b : ℝ) (F : ℝ → Set ℝ) (v : ℝ) :
    extremalRightLowerSelection ρ a b F (a + b - v) =
      extremalLowerSelection ρ a b (fun s ↦ F (a + b - s)) v := by
  rw [extremalRightLowerSelection_apply, extremalLowerSelection_apply, lowerEnvelope_def,
    lowerEnvelope_def, setValuedRightRLIntegral_eq_left_comp_sub, sub_sub_cancel]

private lemma extUpp_reflect (ρ a b : ℝ) (F : ℝ → Set ℝ) (v : ℝ) :
    extremalRightUpperSelection ρ a b F (a + b - v) =
      extremalUpperSelection ρ a b (fun s ↦ F (a + b - s)) v := by
  rw [extremalRightUpperSelection_apply, extremalUpperSelection_apply, upperEnvelope_def,
    upperEnvelope_def, setValuedRightRLIntegral_eq_left_comp_sub, sub_sub_cancel]

private lemma extLow_sel {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (h : IsSelectionOn (setValuedRLIntegral ρ a b (fun s ↦ F (a + b - s)))
      (extremalLowerSelection ρ a b (fun s ↦ F (a + b - s))) a b) :
    IsSelectionOn (setValuedRightRLIntegral ρ a b F) (extremalRightLowerSelection ρ a b F) a b :=
  isSelectionOn_iff.mpr fun u hu ↦ by
    have h1 := (isSelectionOn_iff.mp h) (a + b - u) (reflectMap_mem_Icc_iff.mpr hu)
    rwa [← extLow_reflect, ← setValuedRightRLIntegral_eq_left_comp_sub, sub_sub_cancel] at h1

private lemma extUpp_sel {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (h : IsSelectionOn (setValuedRLIntegral ρ a b (fun s ↦ F (a + b - s)))
      (extremalUpperSelection ρ a b (fun s ↦ F (a + b - s))) a b) :
    IsSelectionOn (setValuedRightRLIntegral ρ a b F) (extremalRightUpperSelection ρ a b F) a b :=
  isSelectionOn_iff.mpr fun u hu ↦ by
    have h1 := (isSelectionOn_iff.mp h) (a + b - u) (reflectMap_mem_Icc_iff.mpr hu)
    rwa [← extUpp_reflect, ← setValuedRightRLIntegral_eq_left_comp_sub, sub_sub_cancel] at h1

/-- Explicit formula $g_-(u) = (J_{b^-}^\rho \underline{f})(u)$ for $\rho \ge 1$. -/
theorem extremalRightLowerSelection_eq_rightRLIntegral
    {ρ a b u : ℝ} {F : ℝ → Set ℝ} (hρ : 1 ≤ ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hIB : IsIntegrablyBoundedOn F a b) :
    extremalRightLowerSelection ρ a b F u = rightRLIntegral ρ b (lowerEnvelope F) u := by
  conv_lhs => rw [← sub_sub_cancel (a + b) u]
  rw [extLow_reflect, extremalLowerSelection_eq_riemannLiouvilleIntegral hρ
      (reflectMap_mem_Icc_iff.mpr hu) (reflect_Icc hne) (reflect_Icc hcomp)
      (isBorelSetValuedOn_reflect_iff.mpr hB) (isIntegrablyBoundedOn_reflect_iff.mpr hIB),
    rightRLIntegral_eq_left_comp_sub ρ a b (lowerEnvelope F) u, low_reflect]

/-- Explicit formula $g_+(u) = (J_{b^-}^\rho \overline{f})(u)$ for $\rho \ge 1$. -/
theorem extremalRightUpperSelection_eq_rightRLIntegral
    {ρ a b u : ℝ} {F : ℝ → Set ℝ} (hρ : 1 ≤ ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hIB : IsIntegrablyBoundedOn F a b) :
    extremalRightUpperSelection ρ a b F u = rightRLIntegral ρ b (upperEnvelope F) u := by
  conv_lhs => rw [← sub_sub_cancel (a + b) u]
  rw [extUpp_reflect, extremalUpperSelection_eq_riemannLiouvilleIntegral hρ
      (reflectMap_mem_Icc_iff.mpr hu) (reflect_Icc hne) (reflect_Icc hcomp)
      (isBorelSetValuedOn_reflect_iff.mpr hB) (isIntegrablyBoundedOn_reflect_iff.mpr hIB),
    rightRLIntegral_eq_left_comp_sub ρ a b (upperEnvelope F) u, upp_reflect]

/-- Right-sided Theorem 3.9(a) ($\rho > 0$, bounded $F$). -/
theorem extremal_right_selections_continuous_of_isBoundedSetValuedOn
    {ρ a b : ℝ} {F : ℝ → Set ℝ} (hρ : 0 < ρ)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hbdd : IsBoundedSetValuedOn F a b) :
    IsHausdorffContinuousOn (setValuedRightRLIntegral ρ a b F) a b ∧
    IsSelectionOn (setValuedRightRLIntegral ρ a b F) (extremalRightLowerSelection ρ a b F) a b ∧
    IsSelectionOn (setValuedRightRLIntegral ρ a b F) (extremalRightUpperSelection ρ a b F) a b ∧
    ContinuousOn (extremalRightLowerSelection ρ a b F) (Icc a b) ∧
    ContinuousOn (extremalRightUpperSelection ρ a b F) (Icc a b) := by
  obtain ⟨hc, h1, h2, h3, h4⟩ := extremal_selections_continuous_of_isBoundedSetValuedOn hρ
    (reflect_Icc hne) (reflect_Icc hcomp) (isBorelSetValuedOn_reflect_iff.mpr hB)
    (isBoundedSetValuedOn_reflect_iff.mpr hbdd)
  exact ⟨by rwa [← isHausdorffContinuousOn_reflect_iff, comp_reflect],
    extLow_sel h1, extUpp_sel h2,
    by rw [← continuousOn_reflect_iff]; simpa only [extLow_reflect] using h3,
    by rw [← continuousOn_reflect_iff]; simpa only [extUpp_reflect] using h4⟩

/-- Right-sided Theorem 3.9(a) ($\rho \ge 1$, integrably bounded $F$). -/
theorem extremal_right_selections_continuous_of_one_le
    {ρ a b : ℝ} {F : ℝ → Set ℝ} (hρ : 1 ≤ ρ)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hIB : IsIntegrablyBoundedOn F a b) :
    IsHausdorffContinuousOn (setValuedRightRLIntegral ρ a b F) a b ∧
    IsSelectionOn (setValuedRightRLIntegral ρ a b F) (extremalRightLowerSelection ρ a b F) a b ∧
    IsSelectionOn (setValuedRightRLIntegral ρ a b F) (extremalRightUpperSelection ρ a b F) a b ∧
    ContinuousOn (extremalRightLowerSelection ρ a b F) (Icc a b) ∧
    ContinuousOn (extremalRightUpperSelection ρ a b F) (Icc a b) := by
  obtain ⟨hc, h1, h2, h3, h4⟩ := extremal_selections_continuous_of_one_le hρ
    (reflect_Icc hne) (reflect_Icc hcomp) (isBorelSetValuedOn_reflect_iff.mpr hB)
    (isIntegrablyBoundedOn_reflect_iff.mpr hIB)
  exact ⟨by rwa [← isHausdorffContinuousOn_reflect_iff, comp_reflect],
    extLow_sel h1, extUpp_sel h2,
    by rw [← continuousOn_reflect_iff]; simpa only [extLow_reflect] using h3,
    by rw [← continuousOn_reflect_iff]; simpa only [extUpp_reflect] using h4⟩

/-- Right-sided Theorem 3.9(b) ($\rho > 1$): BV regularity and variation bounds. -/
theorem extremal_right_selections_bv {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 < ρ) (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hconv : ∀ t ∈ Icc a b, Convex ℝ (F t)) (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b) (hBV : IsHausdorffBoundedVariationOn F a b) :
    IsHausdorffBoundedVariationOn (setValuedRightRLIntegral ρ a b F) a b ∧
    IsSelectionOn (setValuedRightRLIntegral ρ a b F) (extremalRightLowerSelection ρ a b F) a b ∧
    IsSelectionOn (setValuedRightRLIntegral ρ a b F) (extremalRightUpperSelection ρ a b F) a b ∧
    BoundedVariationOn (extremalRightLowerSelection ρ a b F) (Icc a b) ∧
    BoundedVariationOn (extremalRightUpperSelection ρ a b F) (Icc a b) ∧
    eVariationOn (extremalRightLowerSelection ρ a b F) (Icc a b) ≤
      setValuedEVariationOn (setValuedRightRLIntegral ρ a b F) (Icc a b) ∧
    eVariationOn (extremalRightUpperSelection ρ a b F) (Icc a b) ≤
      setValuedEVariationOn (setValuedRightRLIntegral ρ a b F) (Icc a b) := by
  obtain ⟨hbv, h1, h2, h3, h4, h5, h6⟩ := extremal_selections_bv hρ (reflect_Icc hne)
    (reflect_Icc hcomp) (reflect_Icc hconv) (isBorelSetValuedOn_reflect_iff.mpr hB)
    (isIntegrablyBoundedOn_reflect_iff.mpr hIB) (isHausdorffBoundedVariationOn_reflect_iff.mpr hBV)
  refine ⟨by rwa [← isHausdorffBoundedVariationOn_reflect_iff, comp_reflect],
    extLow_sel h1, extUpp_sel h2,
    by rw [← boundedVariationOn_reflect_iff]; simpa only [extLow_reflect] using h3,
    by rw [← boundedVariationOn_reflect_iff]; simpa only [extUpp_reflect] using h4, ?_, ?_⟩
  · rw [← eVariationOn_reflect, ← setValuedEVariationOn_reflect, comp_reflect]
    simpa only [extLow_reflect] using h5
  · rw [← eVariationOn_reflect, ← setValuedEVariationOn_reflect, comp_reflect]
    simpa only [extUpp_reflect] using h6

/-- Right-sided Theorem 3.9(c) ($\rho > 1$): Lipschitz regularity of extremal selections. -/
theorem extremal_right_selections_lipschitz {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 < ρ) (hne : ∀ t ∈ Icc a b, (F t).Nonempty) (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hIB : IsIntegrablyBoundedOn F a b)
    (hLip : IsHausdorffLipschitzOn F a b) :
    IsHausdorffLipschitzOn (setValuedRightRLIntegral ρ a b F) a b ∧
    IsSelectionOn (setValuedRightRLIntegral ρ a b F) (extremalRightLowerSelection ρ a b F) a b ∧
    IsSelectionOn (setValuedRightRLIntegral ρ a b F) (extremalRightUpperSelection ρ a b F) a b ∧
    (∀ L : ℝ, IsHausdorffLipschitzWithOn L (setValuedRightRLIntegral ρ a b F) a b →
      (∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
        |extremalRightLowerSelection ρ a b F u -
          extremalRightLowerSelection ρ a b F v| ≤ L * |u - v|) ∧
      (∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
        |extremalRightUpperSelection ρ a b F u -
          extremalRightUpperSelection ρ a b F v| ≤ L * |u - v|)) := by
  obtain ⟨hlip, h1, h2, hlow⟩ := extremal_selections_lipschitz hρ (reflect_Icc hne)
    (reflect_Icc hcomp) (isBorelSetValuedOn_reflect_iff.mpr hB)
    (isIntegrablyBoundedOn_reflect_iff.mpr hIB) (isHausdorffLipschitzOn_reflect_iff.mpr hLip)
  refine ⟨by rwa [← isHausdorffLipschitzOn_reflect_iff, comp_reflect],
    extLow_sel h1, extUpp_sel h2, fun L hL ↦ ?_⟩
  obtain ⟨ha, hb⟩ := hlow L (comp_reflect ρ a b F ▸ isHausdorffLipschitzWithOn_reflect_iff.mpr hL)
  exact ⟨by rw [← lipschitz_reflect_iff]; simpa only [extLow_reflect] using ha,
    by rw [← lipschitz_reflect_iff]; simpa only [extUpp_reflect] using hb⟩

/-! ### Joint Non-Vacuity Witness for Right-Sided Results -/

/-- Joint non-vacuity witness on $F(t) = [t, t + 1]$ over $[0, 1]$ with $\rho = 3/2$. -/
theorem nonvacuity_right_sided :
    let F : ℝ → Set ℝ := fun t ↦ Icc t (t + 1)
    let ρ : ℝ := 3 / 2
    1 < ρ ∧ (∀ t ∈ Icc (0 : ℝ) 1, (F t).Nonempty) ∧ (∀ t ∈ Icc (0 : ℝ) 1, IsCompact (F t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Convex ℝ (F t)) ∧ IsBorelSetValuedOn F 0 1 ∧
    IsBoundedSetValuedOn F 0 1 ∧ IsIntegrablyBoundedOn F 0 1 ∧
    IsHausdorffBoundedVariationOn F 0 1 ∧ IsHausdorffLipschitzOn F 0 1 ∧
    (∃ g : ℝ → ℝ, IsSelectionOn (setValuedRightRLIntegral ρ 0 1 F) g 0 1 ∧
      ContinuousOn g (Icc 0 1) ∧ BoundedVariationOn g (Icc 0 1) ∧
      eVariationOn g (Icc 0 1) ≤
        setValuedEVariationOn (setValuedRightRLIntegral ρ 0 1 F) (Icc 0 1)) ∧
    (∃ g : ℝ → ℝ, IsSelectionOn (setValuedRightRLIntegral ρ 0 1 F) g 0 1 ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |g u - g v| ≤ L * |u - v|) ∧
      ∀ L : ℝ, IsHausdorffLipschitzWithOn L (setValuedRightRLIntegral ρ 0 1 F) 0 1 →
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |g u - g v| ≤ L * |u - v|) ∧
    (ContinuousOn (extremalRightLowerSelection ρ 0 1 F) (Icc 0 1) ∧
      ContinuousOn (extremalRightUpperSelection ρ 0 1 F) (Icc 0 1) ∧
      BoundedVariationOn (extremalRightLowerSelection ρ 0 1 F) (Icc 0 1) ∧
      BoundedVariationOn (extremalRightUpperSelection ρ 0 1 F) (Icc 0 1)) := by
  intro F ρ
  obtain ⟨hρ, hne, hcomp, hconv, hB, hbdd, hIB, hBV, hLip, -⟩ := nonvacuity_main_theorems
  have hExt_cont := extremal_right_selections_continuous_of_one_le hρ.le hne hcomp hB hIB
  have hExt_bv := extremal_right_selections_bv hρ hne hcomp hconv hB hIB hBV
  exact ⟨hρ, hne, hcomp, hconv, hB, hbdd, hIB, hBV, hLip,
    theorem_maintheorem_right_bv hρ hne hcomp hconv hB hIB hBV,
    theorem_maintheorem_right_lipschitz hρ hne hcomp hB hIB hLip,
    hExt_cont.2.2.2.1, hExt_cont.2.2.2.2, hExt_bv.2.2.2.1, hExt_bv.2.2.2.2.1⟩

end Papers.arxiv_2512_23584

end
