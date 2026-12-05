module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388v1,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2507_09388/README.md. -/
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2507_09388.Likelihood
import PaperLib.Probability.Concentration.Bennett
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Papers.arxiv_2507_09388.NonparametricUpper
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Pi
/-! # Concentration Bounds and Perturbed Gradient-Descent Contraction
Degree concentration, likelihood gradient concentration at $\theta^*$, Laplace noise vector tails,
and deterministic perturbed gradient-descent contraction for `arXiv:2507.09388v1` (Lemmas 6.1, 6.2,
6.4 and Lemmas 7.1, 7.2, 7.3). -/
public section
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability Set Finset
open scoped BigOperators ENNReal Matrix
namespace Papers.arxiv_2507_09388
private lemma exp_neg_nat_mul_log {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Real.exp (-(k : ℝ) * Real.log n) = (n : ℝ) ^ (-(k : ℤ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [show -(k : ℝ) * Real.log n = -((k : ℕ) * Real.log n) by ring, Real.exp_neg,
    Real.exp_nat_mul, Real.exp_log hn_pos, zpow_neg, zpow_natCast]
private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)
private lemma measureReal_exists_fin_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (hn : 1 ≤ n) {P : Fin n → Ω → Prop} {c : ℝ} {z : ℤ}
    (h : ∀ i : Fin n, μ.real { ω | P i ω } ≤ c * (n : ℝ) ^ (z - 1)) :
    μ.real { ω | ∃ i : Fin n, P i ω } ≤ c * (n : ℝ) ^ z := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [show { ω | ∃ i : Fin n, P i ω } = ⋃ i : Fin n, { ω | P i ω } by ext; simp]
  refine (measureReal_iUnion_fintype_le _).trans <| (Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (n : ℝ) * (c * (n : ℝ) ^ (z - 1)) = c * ((n : ℝ) * (n : ℝ) ^ (-1 + z)) by ring_nf,
    zpow_add₀ hn0, zpow_neg_one, ← mul_assoc (n : ℝ), mul_inv_cancel₀ hn0, one_mul]
private lemma measureReal_not_forall_bounds_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} (hn : 1 ≤ n) (d : Ω → Fin n → ℝ) {lo hi center t c : ℝ} {z : ℤ}
    (hlo : t ≤ center - lo) (hhi : t ≤ hi - center)
    (h : ∀ i : Fin n, μ.real { ω | t ≤ |d ω i - center| } ≤ c * (n : ℝ) ^ (z - 1)) :
    μ.real { ω | ¬ ∀ i : Fin n, lo ≤ d ω i ∧ d ω i ≤ hi } ≤ c * (n : ℝ) ^ z := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_exists_fin_le hn h)
  simp only [Set.mem_ofPred_eq, not_forall, not_and_or, not_le] at hω ⊢; rcases hω with ⟨i, h' | h'⟩
  · exact ⟨i, (by linarith : t ≤ center - d ω i).trans (by rw [abs_sub_comm]; exact le_abs_self _)⟩
  · exact ⟨i, (by linarith : t ≤ d ω i - center).trans (le_abs_self _)⟩
private lemma measureReal_norm_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} (hn : 1 ≤ n) (G : Ω → EuclideanSpace ℝ (Fin n)) {t R c : ℝ} {z : ℤ}
    (ht : 0 ≤ t) (hR : Real.sqrt n * t = R)
    (h : ∀ i : Fin n, μ.real { ω | t ≤ |G ω i| } ≤ c * (n : ℝ) ^ (z - 1)) :
    μ.real { ω | ¬ ‖G ω‖ ≤ R } ≤ c * (n : ℝ) ^ z := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_exists_fin_le hn h)
  by_contra hall; simp only [Set.mem_ofPred_eq, not_exists, not_le] at hall; apply hω; rw [← hR]
  refine le_of_sq_le_sq_nonneg ?_ (mul_nonneg (Real.sqrt_nonneg _) ht)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (Finset.sum_le_sum (g := fun _ ↦ t ^ 2) fun i _ ↦ by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (G ω i), hall i]) (hall i).le).trans_eq (by simp)
private lemma sum_pair_incident_one {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ∑ e : Pair n, (if e.fst = i ∨ e.snd = i then (1 : ℝ) else 0) = (n : ℝ) - 1 := by
  rw [← Finset.sum_filter]; refine (Finset.sum_bij (g := fun _ ↦ (1 : ℝ))
    (fun e _ ↦ if e.fst = i then e.snd else e.fst) (fun e _ ↦ Finset.mem_erase.mpr ⟨by
      have h := e.ne; split_ifs with h1 <;> [exact h1 ▸ h.symm; exact h1], Finset.mem_univ _⟩)
    (fun e₁ h₁ e₂ h₂ hq ↦ by
      have he₁ := (Finset.mem_filter.mp h₁).2; have he₂ := (Finset.mem_filter.mp h₂).2
      have hlt₁ := e₁.lt; have hlt₂ := e₂.lt
      simp only [Pair.fst_def, Pair.snd_def] at he₁ he₂ hq hlt₁ hlt₂; split_ifs at hq with a b c
      · exact Subtype.ext (Prod.ext (a.trans b.symm) hq)
      · have h := hlt₁.trans (hq ▸ hlt₂)
        rw [a, he₂.resolve_left b] at h; exact (lt_irrefl i h).elim
      · have h := hlt₂.trans (hq.symm ▸ hlt₁)
        rw [c, he₁.resolve_left a] at h; exact (lt_irrefl i h).elim
      · exact Subtype.ext (Prod.ext hq ((he₁.resolve_left a).trans (he₂.resolve_left c).symm)))
    (fun j hj ↦ (lt_or_gt_of_ne (Finset.ne_of_mem_erase hj)).elim
      (fun h ↦ ⟨⟨(j, i), h⟩, by simp, by simp [h.ne]⟩) (fun h ↦ ⟨⟨(i, j), h⟩, by simp, by simp⟩))
    (fun _ _ ↦ rfl)).trans (by simp [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub hn])
private lemma inv_card_pair_mul_sub_one {n : ℕ} (hn : 2 ≤ n) :
    (Fintype.card (Pair n) : ℝ)⁻¹ * ((n : ℝ) - 1) = 2 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  rw [card_pair_real]; field_simp [hn0, hn1]
private lemma isFiniteMeasure_ofReal_smul_dirac {α : Type*} [MeasurableSpace α] (c : ℝ) (x : α) :
    IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac x) := ⟨by
  simp [Measure.dirac_apply' _ MeasurableSet.univ, ENNReal.ofReal_lt_top]⟩
private lemma integral_edgePairLaw {p ρij : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hρ0 : 0 ≤ ρij)
    (hρ1 : ρij ≤ 1) (h : EdgeObs → ℝ) : ∫ o, h o ∂(edgePairLaw p ρij) =
      (1 - p) * h .unobserved + p * ρij * h .firstWins + p * (1 - ρij) * h .secondWins := by
  have _ := isFiniteMeasure_ofReal_smul_dirac (1 - p) EdgeObs.unobserved
  have _ := isFiniteMeasure_ofReal_smul_dirac (p * ρij) EdgeObs.firstWins
  have _ := isFiniteMeasure_ofReal_smul_dirac (p * (1 - ρij)) EdgeObs.secondWins
  rw [edgePairLaw_def, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p), ENNReal.toReal_ofReal (mul_nonneg hp0 hρ0),
    ENNReal.toReal_ofReal (mul_nonneg hp0 (sub_nonneg.mpr hρ1))]
private lemma integral_indivSingleLaw {n : ℕ} {ρ : Fin n → Fin n → ℝ} (hρ : IsPairwiseProbMatrix ρ)
    (h : Pair n × Bool → ℝ) : ∫ c, h c ∂(indivSingleLaw ρ) = (Fintype.card (Pair n) : ℝ)⁻¹ *
      ∑ e : Pair n, (ρ e.fst e.snd * h (e, true) + (1 - ρ e.fst e.snd) * h (e, false)) := by
  let q : ℝ := (Fintype.card (Pair n) : ℝ)⁻¹; have hq : 0 ≤ q := inv_nonneg.mpr (Nat.cast_nonneg _)
  let ν : Pair n → Measure (Pair n × Bool) := fun e ↦
    ENNReal.ofReal (q * ρ e.fst e.snd) • Measure.dirac (e, true) +
    ENNReal.ofReal (q * (1 - ρ e.fst e.snd)) • Measure.dirac (e, false)
  have hterm : ∀ e, IsFiniteMeasure (ν e) ∧ ∫ c, h c ∂(ν e) =
      q * (ρ e.fst e.snd * h (e, true) + (1 - ρ e.fst e.snd) * h (e, false)) := fun e ↦ by
    have _ := isFiniteMeasure_ofReal_smul_dirac (q * ρ e.fst e.snd) (e, true)
    have _ := isFiniteMeasure_ofReal_smul_dirac (q * (1 - ρ e.fst e.snd)) (e, false)
    refine ⟨inferInstance, ?_⟩
    rw [show ν e = _ from rfl, integral_add_measure Integrable.of_finite Integrable.of_finite]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (mul_nonneg hq (hρ.nonneg _ _)),
      ENNReal.toReal_ofReal (mul_nonneg hq (sub_nonneg.mpr (hρ.le_one _ _)))]; ring
  have hsum : ∀ s : Finset (Pair n),
      IsFiniteMeasure (∑ e ∈ s, ν e) ∧ ∫ x, h x ∂(∑ e ∈ s, ν e) = ∑ e ∈ s, ∫ x, h x ∂(ν e) := by
    intro s; classical induction s using Finset.induction_on with
    | empty => exact ⟨by rw [Finset.sum_empty]; infer_instance, by simp⟩
    | insert a s ha ih =>
      have _ := (hterm a).1; obtain ⟨_, hs⟩ := ih; rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨inferInstance, by
        rw [integral_add_measure Integrable.of_finite Integrable.of_finite, hs]⟩
  rw [indivSingleLaw_def, (hsum Finset.univ).2]; simp_rw [fun e ↦ (hterm e).2, ← Finset.mul_sum]
  rfl
private lemma bernstein_pi_exp_tail {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ e, MeasurableSpace (α e)] [∀ e, DiscreteMeasurableSpace (α e)]
    (μ : ∀ e, Measure (α e)) [∀ e, IsProbabilityMeasure (μ e)] (f : ∀ e, α e → ℝ) (n k : ℕ)
    (b V t : ℝ) (hn : 1 ≤ n) (hb_pos : 0 < b) (ht_pos : 0 < t) (hmean : ∀ e, ∫ x, f e x ∂(μ e) = 0)
    (hbd : ∀ e x, |f e x| ≤ b) (hvar : ∑ e, ∫ x, (f e x) ^ 2 ∂(μ e) ≤ V)
    (hexp : (k : ℝ) * Real.log n * (2 * (V + b * t / 3)) ≤ t ^ 2) :
    (Measure.pi μ).real { ω | t ≤ |∑ e, f e (ω e)| } ≤ 2 * (n : ℝ) ^ (-(k : ℤ)) := by
  let P := Measure.pi μ; let Z : ι → (∀ e, α e) → ℝ := fun e ↦ f e ∘ Function.eval e
  have hpi : ∀ e (g : α e → ℝ), ∫ ω, g (ω e) ∂P = ∫ x, g x ∂(μ e) := fun e g ↦ by
    rw [← (measurePreserving_eval μ e).map_eq,
      integral_map (measurable_pi_apply e).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have hZ_indep : iIndepFun Z P := iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have hZ_meas : ∀ e, AEMeasurable (Z e) P :=
    fun e ↦ (Measurable.of_discrete.comp (measurable_pi_apply e)).aemeasurable
  have hZ_bd : ∀ e, ∀ᵐ ω ∂P, |Z e ω| ≤ b := fun e ↦ ae_of_all _ fun ω ↦ hbd e (ω e)
  have hZ_L2 : ∀ e ∈ (Finset.univ : Finset ι), MemLp (Z e) 2 P :=
    fun e _ ↦ MemLp.of_bound (hZ_meas e).aestronglyMeasurable b (by simpa using hZ_bd e)
  set v : ℝ := ∑ e, ∫ ω, Z e ω ^ 2 ∂P; have hv_le : v ≤ V :=
    (Finset.sum_congr rfl fun e _ ↦ hpi e (fun x ↦ (f e x) ^ 2)).trans_le hvar
  rcases (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ v).eq_or_lt with
    hv0 | hv_pos
  · have hpos := hZ_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hZ_L2 hv0.symm
      ht_pos
    have hneg := (hZ_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg)
      |>.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero (fun e he ↦ (hZ_L2 e he).neg)
      (by simpa only [Function.comp_apply, neg_sq] using hv0.symm) ht_pos
    simp only [Function.comp_apply, Finset.sum_neg_distrib] at hneg
    exact (TauCeti.measureReal_le_abs_le_add.trans (by linarith) :
      P.real { ω | t ≤ |∑ e, Z e ω| } ≤ 0).trans (by positivity)
  · have h1 : -t ^ 2 / (2 * (v + b * t / 3)) ≤ -(k : ℝ) * Real.log n := by
      rw [neg_div, neg_mul, neg_le_neg_iff]
      exact ((le_div_iff₀ (by linarith [mul_pos hb_pos ht_pos])).mpr hexp).trans
        (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith))
    exact (hZ_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate (s := Finset.univ)
      (fun e _ ↦ hZ_meas e) (fun e _ ↦ (hpi e (f e)).trans (hmean e)) (fun e _ ↦ hZ_bd e)
      hb_pos hv_pos ht_pos.le).trans <| (mul_le_mul_of_nonneg_left
      (exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos ht_pos.le) (by norm_num)).trans <|
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by norm_num)).trans_eq
        (by rw [exp_neg_nat_mul_log hn k])
private lemma indiv_bernstein_exp_tail {n m L : ℕ} (k : ℕ) {ρ : Fin n → Fin n → ℝ} (hn : 2 ≤ n)
    (hρ : IsPairwiseProbMatrix ρ) (g : Pair n × Bool → ℝ) (b v₁ t : ℝ) (hb_pos : 0 < b)
    (ht_pos : 0 < t) (hmean : ∫ c, g c ∂(indivSingleLaw ρ) = 0) (hbd : ∀ c, |g c| ≤ b)
    (hvar₁ : ∫ c, (g c) ^ 2 ∂(indivSingleLaw ρ) ≤ v₁)
    (hexp : (k : ℝ) * Real.log n * (2 * ((m : ℝ) * (L : ℝ) * v₁ + b * t / 3)) ≤ t ^ 2) :
    (indivDataMeasure m L ρ).real { D | t ≤ |∑ j : Fin m, ∑ l : Fin L, g (D j l)| } ≤
      2 * (n : ℝ) ^ (-(k : ℤ)) := by
  have _ := isProbabilityMeasure_indivSingleLaw hn hρ
  let eCurry := MeasurableEquiv.piCurry fun (_ : Fin m) (_ : Fin L) ↦ Pair n × Bool
  have hmp : MeasurePreserving eCurry
      (Measure.pi fun _ : (_ : Fin m) × Fin L ↦ indivSingleLaw ρ) (indivDataMeasure m L ρ) := by
    rw [indivDataMeasure_def]; simp_rw [indivUserLaw_def]
    exact TauCeti.measurePreserving_piCurry fun (_ : Fin m) (_ : Fin L) ↦ indivSingleLaw ρ
  rw [← hmp.map_eq, measureReal_def, eCurry.map_apply, ← measureReal_def]
  simpa only [Set.preimage_ofPred_eq, show ∀ ω : ((_ : Fin m) × Fin L) → Pair n × Bool,
    ∑ p, g (ω p) = ∑ j : Fin m, ∑ l : Fin L, g (eCurry ω j l) from fun _ ↦ Fintype.sum_sigma _]
    using bernstein_pi_exp_tail (fun _ : (_ : Fin m) × Fin L ↦ indivSingleLaw ρ) (fun _ ↦ g) n k b
      ((m : ℝ) * (L : ℝ) * v₁) t (by omega) hb_pos ht_pos (fun _ ↦ hmean) (fun _ ↦ hbd)
      ((Finset.sum_le_sum fun _ _ ↦ hvar₁).trans_eq (by simp [Fintype.card_sigma, Nat.cast_mul]))
      hexp
/-! ### 1. Degree definitions and concentration (Edge DP and Lemma 7.1) -/
/-- Observed comparison degree $d_i(\mathcal{G})$ of item `i` in an edge-DP dataset. -/
def edgeDegree {n : ℕ} (Y : EdgeDataset n) (i : Fin n) : ℝ :=
  ∑ e : Pair n, if (e.fst = i ∨ e.snd = i) ∧ Y e ≠ .unobserved then 1 else 0
lemma edgeDegree_def {n : ℕ} (Y : EdgeDataset n) (i : Fin n) : edgeDegree Y i =
    ∑ e : Pair n, if (e.fst = i ∨ e.snd = i) ∧ Y e ≠ .unobserved then 1 else 0 := by rfl
/-- Degree regularity event $\mathcal{A}_0 = \{np/2 \le d_i \le 3np/2\ \forall i\}$ for edge DP. -/
def EdgeDegreeEvent {n : ℕ} (p : ℝ) (Y : EdgeDataset n) : Prop :=
  ∀ i : Fin n, (n : ℝ) * p / 2 ≤ edgeDegree Y i ∧ edgeDegree Y i ≤ 3 * (n : ℝ) * p / 2
@[simp] lemma edgeDegreeEvent_iff {n : ℕ} {p : ℝ} {Y : EdgeDataset n} : EdgeDegreeEvent p Y ↔
    ∀ i : Fin n, (n : ℝ) * p / 2 ≤ edgeDegree Y i ∧ edgeDegree Y i ≤ 3 * (n : ℝ) * p / 2 := Iff.rfl
/-- **Edge-DP degree concentration** (event $\mathcal{A}_0$). -/
theorem edgeDegree_concentration {n : ℕ} {p : ℝ} {ρ : Fin n → Fin n → ℝ} (hn : 2 ≤ n)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hnp : 160 * Real.log n / n ≤ p) (hρ : IsPairwiseProbMatrix ρ) :
    (edgeDataMeasure p ρ).real { Y | ¬ EdgeDegreeEvent p Y } ≤ 2 * (n : ℝ) ^ (-10 : ℤ) := by
  have _ := isProbabilityMeasure_edgeDataMeasure hp0.le hp1 hρ
  have _ : ∀ e : Pair n, IsProbabilityMeasure (edgePairLaw p (ρ e.fst e.snd)) :=
    fun e ↦ isProbabilityMeasure_edgePairLaw hp0.le hp1 (hρ.nonneg _ _) (hρ.le_one _ _)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge : (1 / 2 : ℝ) < Real.log n := lt_of_lt_of_le (lt_trans (by norm_num)
    Real.log_two_gt_d9) (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hnp' : 160 * Real.log n ≤ (n : ℝ) * p := (div_le_iff₀' hn_pos).mp hnp
  set t : ℝ := (2 / 5 : ℝ) * ((n : ℝ) * p); have hn_ge10 : (10 : ℝ) ≤ n := by nlinarith
  refine measureReal_not_forall_bounds_le (by omega) edgeDegree (center := ((n : ℝ) - 1) * p)
    (t := t) (by dsimp [t]; nlinarith) (by dsimp [t]; nlinarith) fun i ↦ ?_
  let g : Pair n → EdgeObs → ℝ := fun e o ↦
    (if (e.fst = i ∨ e.snd = i) ∧ o ≠ .unobserved then (1 : ℝ) else 0) -
      (if e.fst = i ∨ e.snd = i then p else 0)
  have hsum_eq : ∀ Y, ∑ e : Pair n, g e (Y e) = edgeDegree Y i - ((n : ℝ) - 1) * p := fun Y ↦ by
    simp only [g, Finset.sum_sub_distrib, edgeDegree_def]; congr 1
    simp_rw [show ∀ e : Pair n, (if e.fst = i ∨ e.snd = i then p else 0) =
      p * (if e.fst = i ∨ e.snd = i then (1 : ℝ) else 0) from fun _ ↦ by split_ifs <;> ring,
      ← Finset.mul_sum, sum_pair_incident_one (by omega) i]; ring
  rw [edgeDataMeasure_def]; simpa only [hsum_eq, show (-(11 : ℕ) : ℤ) = (-10 : ℤ) - 1 by norm_num]
    using bernstein_pi_exp_tail _ g n 11 1 ((n : ℝ) * p) t (by omega) zero_lt_one (by positivity)
      (fun e ↦ by rw [integral_edgePairLaw hp0.le hp1 (hρ.nonneg _ _) (hρ.le_one _ _)]
                  by_cases h : e.fst = i ∨ e.snd = i <;> simp only [g, h, true_and, false_and,
                    ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true, ↓reduceIte] <;> ring)
      (fun e o ↦ by dsimp [g]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith)
      ((Finset.sum_le_sum (g := fun e ↦ p * (if e.fst = i ∨ e.snd = i then (1 : ℝ) else 0))
        fun e _ ↦ by rw [integral_edgePairLaw hp0.le hp1 (hρ.nonneg _ _) (hρ.le_one _ _)]
                     by_cases h : e.fst = i ∨ e.snd = i
                     · simp only [g, h, true_and, ne_eq, not_true_eq_false, reduceCtorEq,
                         not_false_eq_true, ↓reduceIte]; nlinarith [sq_nonneg p]
                     · simp only [g, h, false_and, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero,
                         not_false_eq_true, zero_pow, mul_zero, add_zero, le_refl]).trans
        (by rw [← Finset.mul_sum, sum_pair_incident_one (by omega) i]; nlinarith))
      (by push_cast; dsimp [t]; nlinarith [mul_pos hn_pos hp0])
/-- Total with-replacement comparisons involving item `i` in an individual-DP dataset. -/
def indivDegree {n m L : ℕ} (D : IndivDataset n m L) (i : Fin n) : ℝ :=
  ∑ k : Fin m, ∑ l : Fin L, if (D k l).1.fst = i ∨ (D k l).1.snd = i then 1 else 0
lemma indivDegree_def {n m L : ℕ} (D : IndivDataset n m L) (i : Fin n) : indivDegree D i =
    ∑ k : Fin m, ∑ l : Fin L, if (D k l).1.fst = i ∨ (D k l).1.snd = i then 1 else 0 := by rfl
/-- Degree regularity event $\mathcal{A}_0 = \{S/2 \le d_i \le 3S/2\ \forall i\}$ ($S = 2mL/n$). -/
def IndivDegreeEvent {n m L : ℕ} (D : IndivDataset n m L) : Prop :=
  ∀ i : Fin n, (m * L : ℝ) / n ≤ indivDegree D i ∧ indivDegree D i ≤ 3 * (m * L : ℝ) / n
@[simp] lemma indivDegreeEvent_iff {n m L : ℕ} {D : IndivDataset n m L} :
    IndivDegreeEvent D ↔ ∀ i : Fin n,
      (m * L : ℝ) / n ≤ indivDegree D i ∧ indivDegree D i ≤ 3 * (m * L : ℝ) / n := Iff.rfl
/-- **Lemma 7.1 (`lem:degree`, $O(n^{-10})$ tail)**: individual-DP degree concentration
(`S = 2mL/n`) with failure probability at most $2 n^{-10}$ under $120 n \log n \le m L$. -/
theorem indivDegree_concentration_ten {n m L : ℕ} {ρ : Fin n → Fin n → ℝ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hL : 1 ≤ L) (hmL : 120 * (n : ℝ) * Real.log n ≤ (m * L : ℝ)) (hρ : IsPairwiseProbMatrix ρ) :
    (indivDataMeasure m L ρ).real { D | ¬ IndivDegreeEvent D } ≤ 2 * (n : ℝ) ^ (-10 : ℤ) := by
  have _ := isProbabilityMeasure_indivDataMeasure (m := m) (L := L) hn hρ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set S : ℝ := 2 * (m * L : ℝ) / n; set t : ℝ := (m * L : ℝ) / n
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have ht_pos : 0 < t := by positivity
  have hcard : (Fintype.card (Pair n) : ℝ) ≠ 0 := by
    rw [card_pair_real]; linarith [mul_pos hn_pos (show (0 : ℝ) < n - 1 by
      linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn])]
  refine measureReal_not_forall_bounds_le (by omega) indivDegree (center := S) (t := t)
    (le_of_eq (by dsimp [S, t]; ring)) (le_of_eq (by dsimp [S, t]; ring)) fun i ↦ ?_
  let g : Pair n × Bool → ℝ :=
    fun c ↦ (if c.1.fst = i ∨ c.1.snd = i then (1 : ℝ) else 0) - 2 / (n : ℝ)
  have hsum_eq : ∀ D : IndivDataset n m L,
      ∑ k : Fin m, ∑ l : Fin L, g (D k l) = indivDegree D i - S := fun D ↦ by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, indivDegree_def, S]; ring
  simpa only [hsum_eq, show (-(11 : ℕ) : ℤ) = (-10 : ℤ) - 1 by norm_num] using
    indiv_bernstein_exp_tail (m := m) (L := L) 11 hn hρ g 1 (2 / (n : ℝ)) t zero_lt_one ht_pos
      (by rw [integral_indivSingleLaw hρ]
          simp_rw [show ∀ e : Pair n, ρ e.fst e.snd * g (e, true) + (1 - ρ e.fst e.snd) *
            g (e, false) = (if e.fst = i ∨ e.snd = i then (1 : ℝ) else 0) - 2 / (n : ℝ) from
              fun _ ↦ by dsimp [g]; ring, Finset.sum_sub_distrib,
            sum_pair_incident_one (by omega) i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [mul_sub, inv_card_pair_mul_sub_one hn, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul,
            sub_self])
      (fun c ↦ by have h1 : 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
                  dsimp [g]; split_ifs <;> rw [abs_le] <;> constructor <;>
                    linarith [show 0 ≤ 2 / (n : ℝ) by positivity])
      (by rw [integral_indivSingleLaw hρ]
          simp_rw [show ∀ e : Pair n, ρ e.fst e.snd * (g (e, true)) ^ 2 +
              (1 - ρ e.fst e.snd) * (g (e, false)) ^ 2 = (1 - 4 / (n : ℝ)) *
                (if e.fst = i ∨ e.snd = i then (1 : ℝ) else 0) + (2 / (n : ℝ)) ^ 2 from
                fun _ ↦ by dsimp [g]; split_ifs <;> ring,
            Finset.sum_add_distrib, ← Finset.mul_sum, sum_pair_incident_one (by omega) i,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [mul_add, ← mul_assoc (Fintype.card (Pair n) : ℝ)⁻¹ (Fintype.card (Pair n) : ℝ),
            inv_mul_cancel₀ hcard, one_mul, mul_left_comm (Fintype.card (Pair n) : ℝ)⁻¹,
            inv_card_pair_mul_sub_one hn, show (1 - 4 / (n : ℝ)) * (2 / (n : ℝ)) +
              (2 / (n : ℝ)) ^ 2 = 2 / (n : ℝ) - (2 / (n : ℝ)) ^ 2 by ring]
          linarith [sq_nonneg (2 / (n : ℝ))])
      (by have ht_log : 120 * Real.log n ≤ t := (le_div_iff₀ hn_pos).mpr (by linarith)
          rw [show (m : ℝ) * (L : ℝ) * (2 / (n : ℝ)) = 2 * t by dsimp [t]; ring]
          push_cast; nlinarith)

/-- **Lemma 7.1 (`lem:degree`)**: individual-DP degree concentration (`S = 2mL/n`). -/
theorem indivDegree_concentration {n m L : ℕ} {ρ : Fin n → Fin n → ℝ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hL : 1 ≤ L) (hmL : 120 * (n : ℝ) * Real.log n ≤ (m * L : ℝ)) (hρ : IsPairwiseProbMatrix ρ) :
    (indivDataMeasure m L ρ).real { D | ¬ IndivDegreeEvent D } ≤ 2 * (n : ℝ) ^ (-9 : ℤ) := by
  refine (indivDegree_concentration_ten hn hm hL hmL hρ).trans ?_
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpow : (n : ℝ) ^ (9 : ℤ) ≤ (n : ℝ) ^ (10 : ℤ) := by
    norm_cast; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have hinv : (n : ℝ) ^ (-10 : ℤ) ≤ (n : ℝ) ^ (-9 : ℤ) := by
    simpa only [zpow_neg] using inv_anti₀ (by positivity) hpow
  linarith
/-! ### 2. Gradient norm concentration at `θ*` (Lemmas 6.1 and 7.2) -/
private lemma pairLoss_deriv_moments {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (x v : ℝ) : F x * (deriv (pairLoss F true) x * v) +
      (1 - F x) * (deriv (pairLoss F false) x * v) = 0 ∧
      F x * (deriv (pairLoss F true) x * v) ^ 2 +
        (1 - F x) * (deriv (pairLoss F false) x * v) ^ 2 ≤ κ₁ ^ 2 / 4 * v ^ 2 := by
  rw [deriv_pairLoss hF true x, deriv_pairLoss hF false x]
  simp only [↓reduceIte, Bool.false_eq_true, sub_zero]; refine ⟨by ring, ?_⟩
  set s : ℝ := deriv F x / (F x * (1 - F x))
  have hq : 0 ≤ F x * (1 - F x) :=
    mul_nonneg (hF.range_open x).1.le (sub_nonneg.mpr (hF.range_open x).2.le)
  have hs2 : s ^ 2 ≤ κ₁ ^ 2 :=
    sq_le_sq' (by linarith [hF.κ₁_pos, div_nonneg (hF.deriv_nonneg x) hq]) (hF.score_lt x).le
  rw [show F x * ((F x - 1) * s * v) ^ 2 + (1 - F x) * (F x * s * v) ^ 2 =
    F x * (1 - F x) * s ^ 2 * v ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (F x - 1 / 2)]) (sq_nonneg v)
private lemma pairDiffVec_sq_eq_ite {n : ℕ} (e : Pair n) (i : Fin n) :
    (pairDiffVec e i) ^ 2 = if e.fst = i ∨ e.snd = i then 1 else 0 := by
  rw [pairDiffVec_apply]
  have hne : e.1.1 ≠ e.1.2 := by simpa only [Pair.fst_def, Pair.snd_def] using e.ne
  simp only [Pair.fst_def, Pair.snd_def]; by_cases h1 : i = e.1.1
  · subst h1; simp [hne]
  · by_cases h2 : i = e.1.2
    · subst h2; simp [hne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]
private lemma abs_pairDiffVec_le_one {n : ℕ} (e : Pair n) (i : Fin n) : |pairDiffVec e i| ≤ 1 :=
  le_of_sq_le_sq_nonneg (by rw [sq_abs, pairDiffVec_sq_eq_ite]; split_ifs <;> norm_num) zero_le_one
/-- Gradient norm event $\mathcal{A}_1$ for edge DP. -/
def EdgeGradEvent {n : ℕ} (F : ℝ → ℝ) (κ₁ p : ℝ) (θs : EuclideanSpace ℝ (Fin n))
    (Y : EdgeDataset n) : Prop :=
  ‖gradient (edgeNegLogLik F Y) θs‖ ≤ 3 * κ₁ * Real.sqrt ((n : ℝ) ^ 2 * p * Real.log n)
@[simp] lemma edgeGradEvent_iff {n : ℕ} {F : ℝ → ℝ} {κ₁ p : ℝ} {θs : EuclideanSpace ℝ (Fin n)}
    {Y : EdgeDataset n} : EdgeGradEvent F κ₁ p θs Y ↔ ‖gradient (edgeNegLogLik F Y) θs‖ ≤
      3 * κ₁ * Real.sqrt ((n : ℝ) ^ 2 * p * Real.log n) := Iff.rfl
/-- **Lemma 6.1 (`lm: gradient norm tail bound`)**: edge-DP gradient concentration at `θ*`. -/
theorem edgeGrad_concentration {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ p : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hnp : 100 * Real.log n / n ≤ p)
    (θs : EuclideanSpace ℝ (Fin n)) : (edgeDataMeasure p (parametricProbMatrix F θs)).real
      { Y | ¬ EdgeGradEvent F κ₁ p θs Y } ≤ 2 * (n : ℝ) ^ (-10 : ℤ) := by
  have hρ := isPairwiseProbMatrix_parametric hF θs
  have _ := isProbabilityMeasure_edgeDataMeasure hp0.le hp1 hρ
  have _ : ∀ e : Pair n,
      IsProbabilityMeasure (edgePairLaw p (parametricProbMatrix F θs e.fst e.snd)) :=
    fun e ↦ isProbabilityMeasure_edgePairLaw hp0.le hp1 (hρ.nonneg _ _) (hρ.le_one _ _)
  have hκ₁ : 0 < κ₁ := hF.κ₁_pos; have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hnp' : 100 * Real.log n ≤ (n : ℝ) * p := (div_le_iff₀' hn_pos).mp hnp
  set t : ℝ := 3 * κ₁ * Real.sqrt ((n : ℝ) * p * Real.log n); have ht_pos : 0 < t := by positivity
  refine measureReal_norm_gt_le (by omega) (fun Y ↦ gradient (edgeNegLogLik F Y) θs) ht_pos.le
    (by dsimp [t]; rw [← mul_assoc, mul_comm (Real.sqrt _), mul_assoc,
      ← Real.sqrt_mul (Nat.cast_nonneg n)]; congr 2; ring) fun i ↦ ?_
  let g : Pair n → EdgeObs → ℝ := fun e o ↦ edgeTermScore F o e θs * pairDiffVec e i
  have hcoord : ∀ Y, (gradient (edgeNegLogLik F Y) θs) i = ∑ e : Pair n, g e (Y e) := fun Y ↦ by
    rw [gradient_edgeNegLogLik hF Y θs]; simp [g]
  rw [edgeDataMeasure_def]; simpa only [← hcoord, show (-(11 : ℕ) : ℤ) = (-10 : ℤ) - 1 by norm_num]
    using bernstein_pi_exp_tail _ g n 11 κ₁ ((n : ℝ) * p * κ₁ ^ 2 / 4) t (by omega) hκ₁ ht_pos
      (fun e ↦ by rw [integral_edgePairLaw hp0.le hp1 (hρ.nonneg _ _) (hρ.le_one _ _)]
                  simp only [g, edgeTermScore_def, zero_mul, mul_zero, zero_add,
                    parametricProbMatrix_def]
                  rw [mul_assoc p, mul_assoc p, ← mul_add, (pairLoss_deriv_moments hF _ _).1,
                    mul_zero])
      (fun e o ↦ by dsimp [g]; rw [abs_mul]; exact (mul_le_mul (abs_edgeTermScore_le hF o e θs)
        (abs_pairDiffVec_le_one e i) (abs_nonneg _) hκ₁.le).trans_eq (mul_one _))
      ((Finset.sum_le_sum (g := fun e ↦ (p * κ₁ ^ 2 / 4) *
          (if e.fst = i ∨ e.snd = i then (1 : ℝ) else 0)) fun e _ ↦ by
        rw [integral_edgePairLaw hp0.le hp1 (hρ.nonneg _ _) (hρ.le_one _ _)]
        simp only [g, edgeTermScore_def, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, zero_add, parametricProbMatrix_def]
        rw [mul_assoc p, mul_assoc p, ← mul_add, ← pairDiffVec_sq_eq_ite]
        exact (mul_le_mul_of_nonneg_left (pairLoss_deriv_moments hF _ _).2 hp0.le).trans_eq
          (by ring)).trans
        (by rw [← Finset.mul_sum, sum_pair_incident_one (by omega) i]; nlinarith [sq_nonneg κ₁]))
      (by have hsq : Real.sqrt ((n : ℝ) * p * Real.log n) ≤ (n : ℝ) * p / 10 :=
            le_of_sq_le_sq_nonneg (by rw [Real.sq_sqrt (by positivity)]; nlinarith) (by positivity)
          have hbt : κ₁ * t / 3 ≤ κ₁ ^ 2 * ((n : ℝ) * p / 10) :=
            (mul_le_mul_of_nonneg_left hsq (sq_nonneg κ₁)).trans_eq' (by dsimp [t]; ring)
          rw [show t ^ 2 = 9 * κ₁ ^ 2 * ((n : ℝ) * p * Real.log n) by
            dsimp [t]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring]
          push_cast; nlinarith [sq_nonneg κ₁, mul_pos (mul_pos hn_pos hp0) hlog_pos])
/-- Gradient norm event $\mathcal{A}_1$ for individual DP (`n * S = 2 * m * L`). -/
def IndivGradEvent {n m L : ℕ} (F : ℝ → ℝ) (κ₁ : ℝ) (θs : EuclideanSpace ℝ (Fin n))
    (D : IndivDataset n m L) : Prop := ‖gradient (indivNegLogLik F D) θs‖ ≤
      Real.sqrt 33 * κ₁ * Real.sqrt (2 * (m : ℝ) * (L : ℝ) * Real.log n)
@[simp] lemma indivGradEvent_iff {n m L : ℕ} {F : ℝ → ℝ} {κ₁ : ℝ}
    {θs : EuclideanSpace ℝ (Fin n)} {D : IndivDataset n m L} : IndivGradEvent F κ₁ θs D ↔
      ‖gradient (indivNegLogLik F D) θs‖ ≤
        Real.sqrt 33 * κ₁ * Real.sqrt (2 * (m : ℝ) * (L : ℝ) * Real.log n) := Iff.rfl
/-- **Lemma 7.2 (`lem:grad`)**: individual-DP gradient concentration at `θ*`. -/
theorem indivGrad_concentration {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) (hmL : 100 * (n : ℝ) * Real.log n ≤ (m * L : ℝ))
    (θs : EuclideanSpace ℝ (Fin n)) : (indivDataMeasure m L (parametricProbMatrix F θs)).real
      { D | ¬ IndivGradEvent F κ₁ θs D } ≤ 2 * (n : ℝ) ^ (-10 : ℤ) := by
  have hρ := isPairwiseProbMatrix_parametric hF θs
  have _ := isProbabilityMeasure_indivDataMeasure (m := m) (L := L) hn hρ
  have hκ₁ : 0 < κ₁ := hF.κ₁_pos; have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set S : ℝ := 2 * (m : ℝ) * (L : ℝ) / n; have hS_pos : 0 < S := by positivity
  have hS_ge : 200 * Real.log n ≤ S := (le_div_iff₀ hn_pos).mpr (by linarith)
  set t : ℝ := Real.sqrt 33 * κ₁ * Real.sqrt (S * Real.log n); have ht_pos : 0 < t := by positivity
  refine measureReal_norm_gt_le (by omega) (fun D ↦ gradient (indivNegLogLik F D) θs) ht_pos.le
    (by dsimp [t]; rw [← mul_assoc, mul_comm (Real.sqrt _), mul_assoc,
      ← Real.sqrt_mul (Nat.cast_nonneg n)]; congr 2; dsimp [S]; field_simp [hn_pos.ne']) fun i ↦ ?_
  let g : Pair n × Bool → ℝ :=
    fun c ↦ deriv (pairLoss F c.2) (θs c.1.fst - θs c.1.snd) * pairDiffVec c.1 i
  have hcoord : ∀ D : IndivDataset n m L,
      ∑ k : Fin m, ∑ l : Fin L, g (D k l) = (gradient (indivNegLogLik F D) θs) i := fun D ↦ by
    rw [gradient_indivNegLogLik hF D θs]; simp [g]
  simpa only [hcoord, show (-(11 : ℕ) : ℤ) = (-10 : ℤ) - 1 by norm_num] using
    indiv_bernstein_exp_tail (m := m) (L := L) 11 hn hρ g κ₁ (κ₁ ^ 2 / (2 * (n : ℝ))) t hκ₁ ht_pos
      (by rw [integral_indivSingleLaw hρ]; simp only [g, parametricProbMatrix_def]
          rw [Finset.sum_eq_zero fun e _ ↦ (pairLoss_deriv_moments hF _ _).1, mul_zero])
      (fun c ↦ by dsimp [g]; rw [abs_mul]; exact (mul_le_mul (abs_deriv_pairLoss_le hF c.2 _)
        (abs_pairDiffVec_le_one c.1 i) (abs_nonneg _) hκ₁.le).trans_eq (mul_one _))
      (by rw [integral_indivSingleLaw hρ]; simp only [g, parametricProbMatrix_def]
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun e ↦ (κ₁ ^ 2 / 4) *
              (if e.fst = i ∨ e.snd = i then (1 : ℝ) else 0)) fun e _ ↦ by
            rw [← pairDiffVec_sq_eq_ite]; exact (pairLoss_deriv_moments hF _ _).2)
            (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq <| by
              rw [← Finset.mul_sum, sum_pair_incident_one (by omega) i,
                mul_left_comm (Fintype.card (Pair n) : ℝ)⁻¹, inv_card_pair_mul_sub_one hn]; ring)
      (by have hsq : Real.sqrt 33 * Real.sqrt (S * Real.log n) / 3 ≤ S / 4 := le_of_sq_le_sq_nonneg
            (by rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
                nlinarith) (by positivity)
          have hbt : κ₁ * t / 3 ≤ S * κ₁ ^ 2 / 4 := ((mul_le_mul_of_nonneg_left hsq
            (sq_nonneg κ₁)).trans_eq (by ring)).trans_eq' (by dsimp [t]; ring)
          rw [show (m : ℝ) * (L : ℝ) * (κ₁ ^ 2 / (2 * (n : ℝ))) = S * κ₁ ^ 2 / 4 by dsimp [S]; ring,
            show t ^ 2 = 33 * κ₁ ^ 2 * (S * Real.log n) by dsimp [t]; rw [mul_pow, mul_pow,
              Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]]
          push_cast; nlinarith [sq_nonneg κ₁, mul_pos hS_pos hlog_pos])
/-! ### 3. Laplace vector tail bound (Lemmas 6.2 and 7.3) -/
/-- Laplace noise regularity event $\mathcal{A}_2$. -/
def LaplaceEvent {n : ℕ} (lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) : Prop :=
  |∑ i : Fin n, w i| ≤ 8 * lam * Real.sqrt ((n : ℝ) * Real.log n) ∧
    ∀ i : Fin n, |w i| ≤ 9 * lam * Real.log n
@[simp] lemma laplaceEvent_iff {n : ℕ} {lam : ℝ} {w : EuclideanSpace ℝ (Fin n)} :
    LaplaceEvent lam w ↔ |∑ i : Fin n, w i| ≤ 8 * lam * Real.sqrt ((n : ℝ) * Real.log n) ∧
      ∀ i : Fin n, |w i| ≤ 9 * lam * Real.log n := Iff.rfl
/-- **Lemmas 6.2 and 7.3 (`lm: Laplace tail bound`, `lem:Laplace`)**: Laplace vector tail bound. -/
theorem laplace_tail_bound {n : ℕ} {lam : ℝ} (hn : 2 ≤ n) (hlog : 16 * Real.log n ≤ n)
    (hlam : 0 < lam) : (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam).real
      { w | ¬ LaplaceEvent lam w } ≤ 3 * (n : ℝ) ^ (-8 : ℤ) := by
  have _ := isProbabilityMeasure_laplaceMeasure hlam 0
  have _ := isProbabilityMeasure_laplacePiMeasure hlam (0 : Fin n → ℝ)
  set P := laplacePiMeasure (0 : Fin n → ℝ) lam; set t : ℝ := 8 * lam * Real.sqrt (n * Real.log n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hrt : Real.sqrt ((n : ℝ) * Real.log n) ≤ (n : ℝ) / 4 :=
    le_of_sq_le_sq_nonneg (by rw [Real.sq_sqrt (by positivity)]; nlinarith) (by positivity)
  set θ : ℝ := 2 * Real.sqrt ((n : ℝ) * Real.log n) / ((n : ℝ) * lam); have hθ0 : 0 < θ := by
    positivity
  have hlamθ2 : lam ^ 2 * θ ^ 2 ≤ 1 / 4 := by
    have hdiv : Real.sqrt ((n : ℝ) * Real.log n) / n ≤ 1 / 4 :=
      (div_le_iff₀ hn_pos).mpr (by linarith)
    have hlamθ : lam * θ ≤ 1 / 2 := by rw [show lam * θ = 2 * (Real.sqrt ((n : ℝ) * Real.log n) / n)
      by dsimp [θ]; field_simp [hlam.ne', hn_pos.ne']]; linarith
    have : |lam * θ| ≤ |(1 / 2 : ℝ)| := by
      rw [abs_of_pos (by positivity)]; exact hlamθ.trans_eq (by norm_num)
    nlinarith [sq_le_sq.mpr this, mul_pow lam θ 2]
  have hone : ∀ sg : ℝ, sg ^ 2 = 1 → P.real { W | t < sg * ∑ i : Fin n, W i } ≤
      (n : ℝ) ^ (-8 : ℤ) := fun sg hsg ↦ by
    have habs_sg : |sg| = 1 := (sq_eq_one_iff.mp hsg).elim (by rintro rfl; simp)
      (by rintro rfl; simp)
    have hs_ioo : θ * sg ∈ Set.Ioo (-lam⁻¹) lam⁻¹ := by
      have hab : |θ * sg| < 1 / lam := (lt_div_iff₀' hlam).mpr (by
        rw [abs_mul, habs_sg, mul_one, abs_of_pos hθ0]; by_contra! hc; nlinarith [mul_pow lam θ 2])
      rw [one_div] at hab; exact abs_lt.mp hab
    have h1 := mgf_id_laplaceMeasure (b := lam) 0 hs_ioo
    simp only [zero_mul, Real.exp_zero, mul_pow, hsg, mul_one] at h1
    have h1_le : mgf (fun x : ℝ ↦ sg * x) (laplaceMeasure 0 lam) θ ≤
        Real.exp (2 * lam ^ 2 * θ ^ 2) := by
      rw [show mgf (fun x : ℝ ↦ sg * x) (laplaceMeasure 0 lam) θ =
        mgf id (laplaceMeasure 0 lam) (θ * sg) by simp only [mgf, id_eq, mul_assoc], h1,
        div_le_iff₀ (by linarith)]
      exact (by nlinarith [show 0 ≤ lam ^ 2 * θ ^ 2 by positivity] :
        1 ≤ (1 + 2 * lam ^ 2 * θ ^ 2) * (1 - lam ^ 2 * θ ^ 2)).trans
        (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * lam ^ 2 * θ ^ 2)])
          (by linarith))
    have hprod : mgf (fun W : Fin n → ℝ ↦ sg * ∑ i : Fin n, W i) P θ =
        (mgf (fun x : ℝ ↦ sg * x) (laplaceMeasure 0 lam) θ) ^ n := by
      dsimp only [P]; rw [laplacePiMeasure_def, show (fun W : Fin n → ℝ ↦ sg * ∑ i : Fin n, W i) =
        fun W ↦ ∑ i : Fin n, sg * W i by ext; rw [Finset.mul_sum], TauCeti.mgf_sum_pi]; simp
    have hint : Integrable (fun W : Fin n → ℝ ↦ Real.exp (θ * (sg * ∑ i : Fin n, W i))) P :=
      mgf_pos_iff.mp (by rw [hprod]; exact pow_pos (by
        rw [show mgf (fun x : ℝ ↦ sg * x) (laplaceMeasure 0 lam) θ =
          mgf id (laplaceMeasure 0 lam) (θ * sg) by simp only [mgf, id_eq, mul_assoc], h1]
        exact div_pos zero_lt_one (by linarith)) n)
    refine ((measureReal_mono fun W h ↦ by simp only [Set.mem_ofPred_eq] at h ⊢; exact le_of_lt h)
      |>.trans (measure_ge_le_exp_mul_mgf t hθ0.le hint)).trans ?_
    rw [hprod]; refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mgf_nonneg h1_le n)
      (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, show -θ * t + ↑n * (2 * lam ^ 2 * θ ^ 2) =
      -((8 : ℕ) : ℝ) * Real.log n by
        have hsq := Real.mul_self_sqrt (show 0 ≤ (n : ℝ) * Real.log n by positivity)
        dsimp [θ, t]; field_simp [hlam.ne', hn_pos.ne']; linear_combination -8 * hsq,
      exp_neg_nat_mul_log (by omega) 8]; norm_num
  have hsum_sub : { W : Fin n → ℝ | t < |∑ i : Fin n, W i| } ⊆
      { W | t < 1 * ∑ i : Fin n, W i } ∪ { W | t < (-1) * ∑ i : Fin n, W i } := fun W h ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq, one_mul, neg_one_mul]; exact lt_abs.mp h
  have hsum_tail : P.real { W | t < |∑ i : Fin n, W i| } ≤ 2 * (n : ℝ) ^ (-8 : ℤ) :=
    ((measureReal_mono hsum_sub).trans (measureReal_union_le _ _)).trans
      ((add_le_add (hone 1 (by norm_num)) (hone (-1) (by norm_num))).trans_eq (by ring))
  have hmax_tail : P.real { W | ∃ i : Fin n, 9 * lam * Real.log n < |W i| } ≤
      (n : ℝ) ^ (-8 : ℤ) := by
    simpa only [one_mul] using measureReal_exists_fin_le (μ := P) (by omega : 1 ≤ n) (c := 1)
      (z := -8) (P := fun i W ↦ 9 * lam * Real.log n < |W i|) fun i ↦
      (laplacePiMeasure_coord_tail hlam (by positivity) i).trans_eq <| by
        rw [show -(9 * lam * Real.log n) / lam = -((9 : ℕ) : ℝ) * Real.log n by
          field_simp [hlam.ne']; norm_num, exp_neg_nat_mul_log (by omega) 9, one_mul]; norm_num
  rw [laplaceEuclideanMeasure_def, measureReal_def]
  change ((P.map (MeasurableEquiv.toLp 2 (Fin n → ℝ))) { w | ¬ LaplaceEvent lam w }).toReal ≤ _
  rw [(MeasurableEquiv.toLp 2 (Fin n → ℝ)).map_apply, ← measureReal_def]
  refine ((measureReal_mono fun W hW ↦ ?_).trans (measureReal_union_le _ _)).trans
    ((add_le_add hsum_tail hmax_tail).trans_eq (by ring))
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, laplaceEvent_iff, not_and_or, not_forall,
    not_le, MeasurableEquiv.coe_toLp, Set.mem_union] using hW
/-! ### 4. Deterministic perturbed gradient descent and MVT Hessian contraction -/
/-- One step of perturbed regularized GD: $\theta - \eta(\nabla f(\theta) + \gamma\theta + w)$. -/
noncomputable def perturbedGDStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ η : ℝ)
    (w θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  θ - η • (gradient f θ + γ • θ + w)
lemma perturbedGDStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ η : ℝ)
    (w θ : EuclideanSpace ℝ (Fin n)) :
    perturbedGDStep f γ η w θ = θ - η • (gradient f θ + γ • θ + w) := by rfl
/-- `t`-th iterate of perturbed regularized gradient descent from `θ₀`. -/
noncomputable def perturbedGDIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ η : ℝ)
    (w θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (perturbedGDStep f γ η w)^[t] θ₀
lemma perturbedGDIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ η : ℝ)
    (w θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    perturbedGDIter f γ η w θ₀ t = (perturbedGDStep f γ η w)^[t] θ₀ := by rfl
@[simp] lemma perturbedGDIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ η : ℝ)
    (w θ₀ : EuclideanSpace ℝ (Fin n)) : perturbedGDIter f γ η w θ₀ 0 = θ₀ := by rfl
lemma perturbedGDIter_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ η : ℝ)
    (w θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : perturbedGDIter f γ η w θ₀ (t + 1) =
      perturbedGDStep f γ η w (perturbedGDIter f γ η w θ₀ t) :=
  Function.iterate_succ_apply' _ t θ₀
private lemma sum_perturbedGDStep {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ η : ℝ}
    {w θ : EuclideanSpace ℝ (Fin n)} (hgrad : ∑ i : Fin n, gradient f θ i = 0) :
    ∑ i : Fin n, perturbedGDStep f γ η w θ i =
      (1 - η * γ) * (∑ i : Fin n, θ i) - η * (∑ i : Fin n, w i) := by
  simp only [perturbedGDStep_def, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hgrad, zero_add]; ring
/-- **Lemma 6.4 (`lm: elementwise sum of perturbed gradient descent`)**. -/
theorem abs_sum_perturbedGDIter_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ η : ℝ}
    {w θ₀ : EuclideanSpace ℝ (Fin n)} (hgrad : ∀ v, ∑ i : Fin n, gradient f v i = 0)
    (hγ : 0 < γ) (hη0 : 0 ≤ η) (hηγ : η * γ ≤ 1) (hθ₀ : ∑ i : Fin n, θ₀ i = 0) (t : ℕ) :
    |∑ i : Fin n, perturbedGDIter f γ η w θ₀ t i| ≤ |∑ i : Fin n, w i| / γ := by
  induction t with
  | zero => rw [perturbedGDIter_zero, hθ₀, abs_zero]; exact div_nonneg (abs_nonneg _) hγ.le
  | succ t ih =>
    rw [perturbedGDIter_succ, sum_perturbedGDStep (hgrad _)]
    have htri := (abs_sub ((1 - η * γ) * ∑ i : Fin n, perturbedGDIter f γ η w θ₀ t i)
        (η * ∑ i : Fin n, w i)).trans_eq <| by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - η * γ), abs_of_nonneg hη0]
    have hid : (1 - η * γ) * (|∑ i : Fin n, w i| / γ) + η * |∑ i : Fin n, w i| =
        |∑ i : Fin n, w i| / γ := by field_simp [hγ.ne']; ring
    linarith [mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - η * γ)]
/-- Two objectives with $\mathbf{1}^\top \nabla f_j \equiv 0$ produce identical coordinate sums. -/
theorem sum_perturbedGDIter_eq {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {γ η : ℝ}
    {w θ₀ : EuclideanSpace ℝ (Fin n)} (hgrad₁ : ∀ v, ∑ i : Fin n, gradient f₁ v i = 0)
    (hgrad₂ : ∀ v, ∑ i : Fin n, gradient f₂ v i = 0) (t : ℕ) : ∑ i : Fin n,
      perturbedGDIter f₁ γ η w θ₀ t i = ∑ i : Fin n, perturbedGDIter f₂ γ η w θ₀ t i := by
  induction t with
  | zero => simp
  | succ t ih => rw [perturbedGDIter_succ, perturbedGDIter_succ, sum_perturbedGDStep (hgrad₁ _),
      sum_perturbedGDStep (hgrad₂ _), ih]
/-- Initial distance bound from `θ₀` to `objPerturbMinimizer f γ w`. -/
theorem norm_sub_objPerturbMinimizer_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hf_conv : ConvexOn ℝ Set.univ f) {γ : ℝ} (hγ : 0 < γ)
    (w θ₀ : EuclideanSpace ℝ (Fin n)) :
    ‖θ₀ - objPerturbMinimizer f γ w‖ ≤ γ⁻¹ * (‖gradient f θ₀‖ + γ * ‖θ₀‖ + ‖w‖) := by
  have hf_diff : Differentiable ℝ f := hf_c2.differentiable (by norm_num)
  have hstrong := mul_norm_sub_le_objPerturbNoise_sub hf_conv hf_diff γ θ₀
    (objPerturbMinimizer f γ w)
  rw [objPerturbNoise_objPerturbMinimizer hf_conv hf_diff hγ w, objPerturbNoise_def,
    show -(gradient f θ₀ + γ • θ₀) - w = -(gradient f θ₀ + γ • θ₀ + w) by abel, norm_neg] at hstrong
  rw [inv_mul_eq_div, le_div_iff₀' hγ]; exact hstrong.trans <| (norm_add_le _ _).trans <|
    (add_le_add (norm_add_le _ _) le_rfl).trans_eq
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ])
private lemma toEuclideanLin_hessianMatrix_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (v u : EuclideanSpace ℝ (Fin n)) : Matrix.toEuclideanLin
      (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f v) u =
      TauCeti.hessianOperator f v u := by
  rw [TauCeti.hessianMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
  rfl
private lemma psd_cauchy_schwarz {n : ℕ} {A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n)} (hA_sym : A.IsSymmetric) {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hA_psd : ∀ u ∈ S, 0 ≤ inner ℝ u (A u)) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S)
    (hy : y ∈ S) : inner ℝ y (A x) ^ 2 ≤ inner ℝ y (A y) * inner ℝ x (A x) := by
  have hd := discrim_le_zero (a := inner ℝ x (A x)) (b := 2 * inner ℝ y (A x))
    (c := inner ℝ y (A y)) fun t ↦ by
      have hnn := hA_psd (y + t • x) (S.add_mem hy (S.smul_mem t hx))
      have hsym : inner ℝ x (A y) = inner ℝ y (A x) := by
        rw [real_inner_comm, hA_sym y x, real_inner_comm]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hsym] at hnn; linarith
  rw [discrim] at hd; linarith
private lemma norm_linear_sub_grad_le_of_hessian_bounds {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {α β ρ : ℝ} (hρ : 0 ≤ ρ)
    (a b d_S : EuclideanSpace ℝ (Fin n)) (hd_S : d_S ∈ S)
    (hy : α • d_S - β • (gradient f a - gradient f b) ∈ S)
    (hHd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, TauCeti.hessianOperator f (b + τ • (a - b)) (a - b) =
      TauCeti.hessianOperator f (b + τ • (a - b)) d_S)
    (hA : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ S,
      0 ≤ α * ‖u‖ ^ 2 - β * inner ℝ u (TauCeti.hessianOperator f (b + τ • (a - b)) u) ∧
        α * ‖u‖ ^ 2 - β * inner ℝ u (TauCeti.hessianOperator f (b + τ • (a - b)) u) ≤ ρ * ‖u‖ ^ 2) :
    ‖α • d_S - β • (gradient f a - gradient f b)‖ ≤ ρ * ‖d_S‖ := by
  set d := a - b; set y := α • d_S - β • (gradient f a - gradient f b)
  have hH_cont := (hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous
  have hpath : Continuous (fun τ : ℝ ↦ b + τ • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont_S : Continuous (fun τ : ℝ ↦ inner ℝ y (TauCeti.hessianOperator f (b + τ • d) d_S)) :=
    continuous_const.inner ((hH_cont.comp hpath).clm_apply continuous_const)
  have hftc : inner ℝ y (gradient f a - gradient f b) =
      ∫ τ in (0 : ℝ)..1, inner ℝ y (TauCeti.hessianOperator f (b + τ • d) d_S) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ inner ℝ y (gradient f (b + s • d)))
      (f' := fun τ : ℝ ↦ inner ℝ y (TauCeti.hessianOperator f (b + τ • d) d)) (fun τ _ ↦ by
        have hline : HasDerivAt (fun s : ℝ ↦ b + s • d) d τ := by
          simpa using ((hasDerivAt_id τ).smul_const d).const_add b
        simpa only [Function.comp_def, innerSL_apply_apply] using (innerSL ℝ y)
          |>.hasFDerivAt.comp_hasDerivAt τ (hf.contDiffAt.hasDerivAt_gradient_comp hline))
      ((continuous_const.inner
        ((hH_cont.comp hpath).clm_apply continuous_const)).intervalIntegrable 0 1)
    rw [one_smul, add_sub_cancel, zero_smul, add_zero, ← inner_sub_right] at h
    exact h.symm.trans (intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hτ; rw [hHd τ hτ])
  have hy_sq : ‖y‖ ^ 2 = ∫ τ in (0 : ℝ)..1,
      (α * inner ℝ y d_S - β * inner ℝ y (TauCeti.hessianOperator f (b + τ • d) d_S)) := by
    have h1 : ‖y‖ ^ 2 = α * inner ℝ y d_S - β * inner ℝ y (gradient f a - gradient f b) := by
      conv_lhs => rw [← real_inner_self_eq_norm_sq]; arg 2; change α • d_S - β • _
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    rw [h1, hftc, intervalIntegral.integral_sub (μ := volume) intervalIntegrable_const
      ((hcont_S.intervalIntegrable 0 1).const_mul β), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, sub_zero, one_smul]
  have hint := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ ↦ ρ * ‖y‖ * ‖d_S‖)
    zero_le_one (intervalIntegrable_const.sub ((hcont_S.intervalIntegrable 0 1).const_mul β))
    intervalIntegrable_const fun τ hτ ↦ by
      set z := b + τ • d; let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
        α • LinearMap.id - β • (TauCeti.hessianOperator f z).toLinearMap
      have hH_sym := (hf.contDiffAt (x := z)).isSelfAdjoint_hessianOperator.isSymmetric
      have hA_ev : ∀ u v, inner ℝ u (A v) =
          α * inner ℝ u v - β * inner ℝ u (TauCeti.hessianOperator f z v) := fun u v ↦ by
        simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          inner_sub_right, real_inner_smul_right]; rfl
      have hA_b : ∀ u ∈ S, 0 ≤ inner ℝ u (A u) ∧ inner ℝ u (A u) ≤ ρ * ‖u‖ ^ 2 := fun u hu ↦ by
        rw [hA_ev, real_inner_self_eq_norm_sq]; exact hA τ hτ u hu
      have hcs := psd_cauchy_schwarz (fun u v ↦ by
        simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
          inner_sub_right, real_inner_smul_left, real_inner_smul_right, hH_sym u v])
        (fun u hu ↦ (hA_b u hu).1) hd_S hy; rw [← hA_ev y d_S]
      exact le_of_sq_le_sq_nonneg (hcs.trans ((mul_le_mul (hA_b y hy).2 (hA_b d_S hd_S).2
        (hA_b d_S hd_S).1 (by positivity)).trans_eq (by ring))) (by positivity)
  rw [← hy_sq, intervalIntegral.integral_const, sub_zero, one_smul] at hint
  rcases (norm_nonneg y).eq_or_lt with h0 | hy_pos <;>
    [exact h0 ▸ mul_nonneg hρ (norm_nonneg d_S); nlinarith]
private lemma hessianOperator_bounds_of_convex {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hf_conv : ConvexOn ℝ Set.univ f) {M : ℝ}
    (hupper : ∀ v u : EuclideanSpace ℝ (Fin n), inner ℝ u (Matrix.toEuclideanLin
      (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f v) u) ≤ M * ‖u‖ ^ 2)
    (z u : EuclideanSpace ℝ (Fin n)) : 0 ≤ inner ℝ u (TauCeti.hessianOperator f z u) ∧
      inner ℝ u (TauCeti.hessianOperator f z u) ≤ M * ‖u‖ ^ 2 :=
  ⟨by rw [real_inner_comm]; exact (hf_conv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem
      (Filter.Eventually.of_forall fun x ↦ hf_c2.differentiable (by norm_num) x)
      hf_c2.contDiffAt.hasFDerivAt_gradient).inner_nonneg_left u,
   by simpa only [toEuclideanLin_hessianMatrix_eq] using hupper z u⟩
/-- **Hessian-to-Lipschitz bridge**: $C^2$ convex `f` with Hessian bounded by `M` is `M`-smooth. -/
theorem norm_gradient_sub_le_of_hessian_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hf_conv : ConvexOn ℝ Set.univ f) {M : ℝ} (hM : 0 ≤ M)
    (hupper : ∀ v u : EuclideanSpace ℝ (Fin n), inner ℝ u (Matrix.toEuclideanLin
      (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f v) u) ≤ M * ‖u‖ ^ 2)
    (a b : EuclideanSpace ℝ (Fin n)) : ‖gradient f a - gradient f b‖ ≤ M * ‖a - b‖ := by
  simpa using norm_linear_sub_grad_le_of_hessian_bounds hf_c2 (S := ⊤) (α := 0) (β := -1) hM
    a b (a - b) Submodule.mem_top Submodule.mem_top (fun _ _ ↦ rfl) fun τ _ u _ ↦ by
      have ⟨hlo, hup⟩ := hessianOperator_bounds_of_convex hf_c2 hf_conv hupper (b + τ • (a - b)) u
      exact ⟨by linarith, by linarith⟩
/-- One-step deterministic contraction of perturbed GD to `objPerturbMinimizer f γ w`. -/
theorem norm_perturbedGDStep_sub_minimizer_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hf_conv : ConvexOn ℝ Set.univ f) {γ M η : ℝ} (hγ : 0 < γ)
    (hM : 0 ≤ M) (hη0 : 0 < η) (hηM : η * (γ + M) ≤ 1)
    (hupper : ∀ v u : EuclideanSpace ℝ (Fin n), inner ℝ u (Matrix.toEuclideanLin
      (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f v) u) ≤ M * ‖u‖ ^ 2)
    (w θ : EuclideanSpace ℝ (Fin n)) : ‖perturbedGDStep f γ η w θ - objPerturbMinimizer f γ w‖ ≤
      (1 - η * γ) * ‖θ - objPerturbMinimizer f γ w‖ := by
  have hf_diff : Differentiable ℝ f := hf_c2.differentiable (by norm_num)
  set θt := objPerturbMinimizer f γ w; have hstep_t : perturbedGDStep f γ η w θt = θt := by
    have h := objPerturbNoise_objPerturbMinimizer hf_conv hf_diff hγ w
    rw [objPerturbNoise_def] at h; rw [perturbedGDStep_def,
      show gradient f θt + γ • θt + w = 0 by rw [← h]; abel, smul_zero, sub_zero]
  rw [show perturbedGDStep f γ η w θ - θt = (1 - η * γ) • (θ - θt) -
      η • (gradient f θ - gradient f θt) by
        conv_lhs => rw [← hstep_t]; rw [perturbedGDStep_def, perturbedGDStep_def]
        module]
  exact norm_linear_sub_grad_le_of_hessian_bounds hf_c2 (S := ⊤) (by nlinarith) θ θt (θ - θt)
    Submodule.mem_top Submodule.mem_top (fun _ _ ↦ rfl) fun τ _ u _ ↦ by
      have ⟨hlo, hup⟩ := hessianOperator_bounds_of_convex hf_c2 hf_conv hupper (θt + τ • (θ - θt)) u
      exact ⟨by nlinarith [sq_nonneg ‖u‖], by nlinarith⟩
/-- **Multi-step exponential GD contraction** with step size `η = (γ + M)⁻¹`. -/
theorem norm_perturbedGDIter_sub_minimizer_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hf_conv : ConvexOn ℝ Set.univ f) {γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M)
    (hupper : ∀ v u : EuclideanSpace ℝ (Fin n), inner ℝ u (Matrix.toEuclideanLin
      (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f v) u) ≤ M * ‖u‖ ^ 2)
    (w θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖perturbedGDIter f γ (γ + M)⁻¹ w θ₀ t - objPerturbMinimizer f γ w‖ ≤
      Real.exp (-(t : ℝ) * γ / (γ + M)) * ‖θ₀ - objPerturbMinimizer f γ w‖ := by
  have hγM : 0 < γ + M := by linarith
  have hnn : 0 ≤ 1 - (γ + M)⁻¹ * γ := by
    nlinarith [inv_pos.mpr hγM, (inv_mul_cancel₀ hγM.ne').le]
  have hpow : ∀ k : ℕ, ‖perturbedGDIter f γ (γ + M)⁻¹ w θ₀ k - objPerturbMinimizer f γ w‖ ≤
      (1 - (γ + M)⁻¹ * γ) ^ k * ‖θ₀ - objPerturbMinimizer f γ w‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [perturbedGDIter_succ, pow_succ']
      exact (norm_perturbedGDStep_sub_minimizer_le hf_c2 hf_conv hγ hM (inv_pos.mpr hγM)
        (inv_mul_cancel₀ hγM.ne').le hupper w _).trans
        ((mul_le_mul_of_nonneg_left ih hnn).trans_eq (by ring))
  have hle : 1 - (γ + M)⁻¹ * γ ≤ Real.exp (-((γ + M)⁻¹ * γ)) := by
    linarith [Real.add_one_le_exp (-((γ + M)⁻¹ * γ))]
  exact (hpow t).trans <| mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hnn hle t).trans_eq
    (by rw [← Real.exp_nat_mul]; congr 1; field_simp [hγM.ne'])) (norm_nonneg _)
/-- **Deterministic MVT Hessian contraction on $\mathbf{1}^\perp$**. -/
theorem norm_gdStep_sub_le_of_hessian_bounds {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {μ M γ η : ℝ} (hμ0 : 0 ≤ μ) (hμM : μ ≤ M) (hη0 : 0 < η)
    (hηM : η * (γ + M) ≤ 1) (a b : EuclideanSpace ℝ (Fin n))
    (hlower : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, u i = 0 →
      μ * ‖u‖ ^ 2 ≤ inner ℝ u (Matrix.toEuclideanLin
        (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) f (b + τ • (a - b))) u))
    (hupper : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u : EuclideanSpace ℝ (Fin n), inner ℝ u
      (Matrix.toEuclideanLin (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
        f (b + τ • (a - b))) u) ≤ M * ‖u‖ ^ 2)
    (hsum0 : ∀ v : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, gradient f v i = 0) :
    ‖(a - η • (gradient f a + γ • a)) - (b - η • (gradient f b + γ • b))‖ ≤ (1 - η * (γ + μ)) *
      ‖a - b‖ + (1 - η * γ) * |∑ i : Fin n, (a i - b i)| / Real.sqrt n := by
  by_cases hn0 : n = 0
  · subst hn0; obtain rfl : a = b := by ext i; exact Fin.elim0 i
    simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have h1ηγ : 0 ≤ 1 - η * γ := by nlinarith
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have h1ηγμ : 0 ≤ 1 - η * (γ + μ) := by nlinarith
  have hinner_ones : ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ ones v = ∑ i : Fin n, v i := fun v ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ones]
  have hH_ones : ∀ z : EuclideanSpace ℝ (Fin n), TauCeti.hessianOperator f z ones = 0 := fun z ↦ by
    refine ext_inner_right ℝ fun w ↦ ?_
    have hsym : inner ℝ (TauCeti.hessianOperator f z ones) w =
        inner ℝ ones (TauCeti.hessianOperator f z w) :=
      (hf.contDiffAt (x := z)).isSelfAdjoint_hessianOperator.isSymmetric ones w
    rw [inner_zero_left, hsym]; have hline : HasDerivAt (fun t : ℝ ↦ z + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
    have hcomp := (innerSL ℝ ones).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hf.contDiffAt (x := z + (0 : ℝ) • w)).hasDerivAt_gradient_comp hline)
    have hd0 : HasDerivAt (fun t : ℝ ↦ inner ℝ ones (gradient f (z + t • w))) 0 0 := by
      rw [show (fun t : ℝ ↦ inner ℝ ones (gradient f (z + t • w))) = fun _ ↦ (0 : ℝ) from
        funext fun t ↦ by rw [hinner_ones, hsum0]]; exact hasDerivAt_const 0 0
    simpa only [Function.comp_def, innerSL_apply_apply, zero_smul, add_zero] using hcomp.unique hd0
  let d := a - b; let s : ℝ := (∑ i : Fin n, (a i - b i)) / (n : ℝ)
  let d_par : EuclideanSpace ℝ (Fin n) := s • ones; let d_perp := d - d_par
  have hd_perp_sum : ∑ i : Fin n, d_perp i = 0 := by
    simp only [d_perp, d_par, d, ones, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, s]
    field_simp [hn_pos.ne']; ring
  have hd_perp_norm : ‖d_perp‖ ≤ ‖d‖ := by
    have horth : inner ℝ d_perp d_par = 0 := by
      rw [show d_par = s • ones from rfl, real_inner_smul_right, real_inner_comm, hinner_ones,
        hd_perp_sum, mul_zero]
    rw [show d = d_perp + d_par by simp [d_perp]]
    exact le_of_sq_le_sq_nonneg (by rw [norm_add_sq_real, horth]; nlinarith [sq_nonneg ‖d_par‖])
      (norm_nonneg _)
  have hd_par_norm : ‖d_par‖ = |∑ i : Fin n, (a i - b i)| / Real.sqrt n := by
    have hones_norm : ‖ones‖ = Real.sqrt n := by
      rw [← Real.sqrt_sq (norm_nonneg ones), EuclideanSpace.real_norm_sq_eq]; simp [ones]
    rw [show d_par = s • ones from rfl, norm_smul, Real.norm_eq_abs, hones_norm,
      show |s| = |∑ i : Fin n, (a i - b i)| / (n : ℝ) by dsimp [s]; rw [abs_div, abs_of_pos hn_pos]]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; rw [Real.sq_sqrt hn_pos.le]
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker (innerSL ℝ ones).toLinearMap
  have hmemS : ∀ u, u ∈ S ↔ ∑ i : Fin n, u i = 0 := fun u ↦ by
    simp only [S, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply, hinner_ones]
  have hy_bound := norm_linear_sub_grad_le_of_hessian_bounds hf (S := S) (α := 1 - η * γ) (β := η)
    h1ηγμ a b d_perp ((hmemS _).mpr hd_perp_sum) ((hmemS _).mpr <| by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hd_perp_sum, hsum0 a, hsum0 b, sub_self, mul_zero])
    (fun τ _ ↦ by rw [show a - b = d_perp + s • ones by dsimp [d_perp, d_par, d]; abel,
      map_add, map_smul, hH_ones, smul_zero, add_zero]) (fun τ hτ u hu ↦ by
      have hlo : μ * ‖u‖ ^ 2 ≤ inner ℝ u (TauCeti.hessianOperator f (b + τ • (a - b)) u) := by
        simpa only [toEuclideanLin_hessianMatrix_eq] using hlower τ hτ u ((hmemS u).mp hu)
      have hup : inner ℝ u (TauCeti.hessianOperator f (b + τ • (a - b)) u) ≤ M * ‖u‖ ^ 2 := by
        simpa only [toEuclideanLin_hessianMatrix_eq] using hupper τ hτ u
      exact ⟨by nlinarith [sq_nonneg ‖u‖], by nlinarith [sq_nonneg ‖u‖]⟩)
  rw [show (a - η • (gradient f a + γ • a)) - (b - η • (gradient f b + γ • b)) =
      ((1 - η * γ) • d_perp - η • (gradient f a - gradient f b)) + (1 - η * γ) • d_par by
        rw [show (a - η • (gradient f a + γ • a)) - (b - η • (gradient f b + γ • b)) =
          (1 - η * γ) • (a - b) - η • (gradient f a - gradient f b) by module,
          show a - b = d_perp + d_par by dsimp [d_perp, d]; abel]; module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1ηγ, hd_par_norm, mul_div_assoc]
  linarith [hy_bound, mul_le_mul_of_nonneg_left hd_perp_norm h1ηγμ]
end Papers.arxiv_2507_09388
