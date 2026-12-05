module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Cheng, Reese Lance, Nikhil
   Nagabandi, Andrey Smirnov, "Quantum Difference Equations for Grassmannians", arXiv:2510.21653
   (v1), https://arxiv.org/abs/2510.21653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2510_21653.Combinatorics
public import Papers.arxiv_2510_21653.QuantumCohomology
public import Papers.arxiv_2510_21653.SymmetricPolynomials
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Cohomological Bethe Ansatz for Grassmannians

Formalization of Subsection 3.5 (`Proposition 3.6`, lines 689–740) of Xingyu Cheng, Reese Lance,
Nikhil Nagabandi, and Andrey Smirnov, *Quantum Difference Equations for Grassmannians*
(`arXiv:2510.21653v1`). All results are proved under standard Lean axioms.

## Main declarations

- **Cohomological Bethe equations & saddle-point limit (`Subsection 3.5`, `Proposition 3.6`)**:
  `CohBetheEq`, `cohBetheEq_def`, `cohBetheEq_iff`, `tendsto_digamma_div_add_log`,
  `tendsto_mul_digamma_div`, `tendsto_real_digamma_div_add_log`, `cohSaddlePointExpr`,
  `tendsto_cohSaddlePointExpr`, `tendsto_complex_digamma_div_add_sub_log`,
  `tendsto_complex_digamma_div_add_log`, `cohComplexSaddlePointExpr`,
  `tendsto_cohComplexSaddlePointExpr`, `cohBetheEq_of_complex_saddlePoint`,
  `cohBetheEq_of_saddlePoint_limit`.
- **Cohomological Bethe vectors (`Subsection 3.5`, lines 730–739)**: `cohAlternantMat`,
  `factSchurDet`, `factSchurDet_eq_evalFactSchur`, `cohOffShellBetheVector`,
  `cohOffShellBetheVector_apply`, `cohOffShellBetheVector_eq_factSchurDet`, `cohQuantumMultMat`,
  `cohAlternantMat_det_pieri_bethe`, `factSchurDet_pieri_bethe`, `evalFactSchur_pieri_bethe`,
  `cohQuantumMultMat_transpose_mulVec_betheVector`, `mcOperator_basisVec_apply`,
  `mcOperator_transpose_betheVector`.

## Source correspondence

- `maindraft.tex`:
  - Section 3.5 (`Proposition 3.6`, lines 689–728): `CohBetheEq`, `cohSaddlePointExpr`,
    `tendsto_cohSaddlePointExpr`, `cohComplexSaddlePointExpr`, `tendsto_cohComplexSaddlePointExpr`,
    `cohBetheEq_of_complex_saddlePoint`, `cohBetheEq_of_saddlePoint_limit`.
  - Section 3.5 (lines 730–739): `cohAlternantMat`, `factSchurDet`,
    `factSchurDet_eq_evalFactSchur`, `cohOffShellBetheVector`,
    `cohOffShellBetheVector_eq_factSchurDet`, `cohQuantumMultMat`,
    `cohAlternantMat_det_pieri_bethe`, `factSchurDet_pieri_bethe`, `evalFactSchur_pieri_bethe`,
    `cohQuantumMultMat_transpose_mulVec_betheVector`, `mcOperator_transpose_betheVector`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_21653

open scoped Matrix

/-! ### Private combinatorics & determinant helpers -/

private lemma cohFallingFact_eq_prod {R : Type*} [CommRing R] (x : R) (u : ℕ → R) (b : ℕ) :
    cohFallingFact x u b = ∏ m ∈ Finset.range b, (x - u m) := by
  induction b with
  | zero => simp
  | succ b ih => simp [ih, Finset.prod_range_succ]

private lemma sign_finRotate_eq (k : ℕ) :
    Equiv.Perm.sign (finRotate k) = (-1 : ℤˣ) ^ (k - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [← Fin.cycleRange_last, Fin.sign_cycleRange]; simp

private lemma tendsto_sum_finset {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Subsection 3.5: Cohomological Bethe Equations and Saddle-Point Limit -/

/-- **Cohomological Bethe ansatz equations** for $\mathrm{Gr}(k, n)$ (`Subsection 3.5`, line 723):
$\prod_{\ell = 0}^{n - 1} (x_j - u_\ell) = (-1)^{k - 1} z$ for each $j \in \mathrm{Fin}\,k$. -/
def CohBetheEq {R : Type*} [CommRing R] (k n : ℕ) (x : Fin k → R) (u : ℕ → R) (z : R) : Prop :=
  ∀ j : Fin k, ∏ l ∈ Finset.range n, (x j - u l) = (-1 : R) ^ (k - 1) * z

/-- Unfolds `CohBetheEq`. -/
theorem cohBetheEq_def {R : Type*} [CommRing R] (k n : ℕ) (x : Fin k → R) (u : ℕ → R) (z : R) :
    CohBetheEq k n x u z ↔
      ∀ j : Fin k, ∏ l ∈ Finset.range n, (x j - u l) = (-1 : R) ^ (k - 1) * z :=
  Iff.rfl

/-- Characterization of `CohBetheEq` via the cohomological falling factorial `(x_j | u)^n`. -/
@[simp, grind =] theorem cohBetheEq_iff {R : Type*} [CommRing R] (k n : ℕ)
    (x : Fin k → R) (u : ℕ → R) (z : R) :
    CohBetheEq k n x u z ↔ ∀ j : Fin k, cohFallingFact (x j) u n = (-1 : R) ^ (k - 1) * z := by
  simp only [CohBetheEq, cohFallingFact_eq_prod]

/-- Asymptotic digamma identity $\psi(a/\epsilon + c) - \ln(a/\epsilon + c) \to 0$ as
$\epsilon \to 0^+$ for $a > 0$. -/
theorem tendsto_digamma_div_add_log {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ Real.digamma (a / ε + c) - Real.log (a / ε + c))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ (a / ε + c)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Filter.Tendsto (fun ε : ℝ ↦ ε / (a + c * ε)) (nhds 0) (nhds 0) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ ε / (a + c * ε)) 0 :=
        continuousAt_id.div
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          (by simp [ha.ne'])
      simpa using hc.tendsto
    have h2 := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) h1
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hne : ε ≠ 0 := hε.ne'
    field_simp [hne]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ hlim
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a / ε + c := by
    rcases le_or_gt 0 c with hc | hc
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact add_pos_of_pos_of_nonneg (div_pos ha hε) hc
    · have hlt : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < a / (-c) :=
        tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
          (gt_mem_nhds (div_pos ha (neg_pos.mpr hc)))
      filter_upwards [self_mem_nhdsWithin, hlt] with ε (hε : 0 < ε) hε_lt
      have h1 : ε * -c < a := (lt_div_iff₀ (neg_pos.mpr hc)).mp hε_lt
      rw [div_add' a c ε hε.ne']
      exact div_pos (by linarith) hε
  filter_upwards [hev] with ε hpos
  rw [norm_norm, Real.norm_eq_abs, ← one_div]
  exact Real.abs_digamma_sub_log_le hpos

private lemma tendsto_mul_log_zero :
    Filter.Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt : Filter.Tendsto (fun ε : ℝ ↦ 2 * Real.sqrt ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (2 : ℝ) * Real.sqrt ε) 0 :=
      continuousAt_const.mul Real.continuous_sqrt.continuousAt
    have h0 : Filter.Tendsto (fun ε : ℝ ↦ 2 * Real.sqrt ε) (nhds 0) (nhds 0) := by
      simpa using hc.tendsto
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  refine squeeze_zero_norm' ?_ hsqrt
  have hlt1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < 1 :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hlt1] with ε (hε : 0 < ε) hε1
  rw [norm_norm, Real.norm_eq_abs,
    abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hε.le (Real.log_nonpos hε.le hε1.le))]
  have hlog : Real.log (Real.sqrt ε)⁻¹ ≤ (Real.sqrt ε)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hε))
  rw [Real.log_inv, Real.log_sqrt hε.le] at hlog
  have hmul := mul_le_mul_of_nonneg_left (by linarith : -Real.log ε ≤ 2 * (Real.sqrt ε)⁻¹) hε.le
  calc -(ε * Real.log ε) = ε * (-Real.log ε) := by ring
    _ ≤ ε * (2 * (Real.sqrt ε)⁻¹) := hmul
    _ = 2 * Real.sqrt ε := by
      have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
      have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
      calc ε * (2 * (Real.sqrt ε)⁻¹) = 2 * (Real.sqrt ε * Real.sqrt ε) * (Real.sqrt ε)⁻¹ := by
            rw [hsq]; ring
        _ = 2 * Real.sqrt ε := by field_simp [hne]

/-- Scaled digamma limit $\epsilon\,\psi(a/\epsilon + c) \to 0$ as $\epsilon \to 0^+$
for $a > 0$. -/
theorem tendsto_mul_digamma_div {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ ε * Real.digamma (a / ε + c))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Filter.Tendsto (fun ε : ℝ ↦ ε * (Real.digamma (a / ε + c) - Real.log (a / ε + c)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) Filter.tendsto_id).mul
      (tendsto_digamma_div_add_log ha c)
  have h2 : Filter.Tendsto (fun ε : ℝ ↦ ε * Real.log (a / ε + c))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hlin : ContinuousAt (fun ε : ℝ ↦ a + c * ε) 0 :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    have hlog : ContinuousAt (fun ε : ℝ ↦ Real.log (a + c * ε)) 0 :=
      ContinuousAt.comp (g := Real.log) (f := fun ε : ℝ ↦ a + c * ε)
        (Real.continuousAt_log (by simpa using ha.ne' : a + c * 0 ≠ 0)) hlin
    have hcont : ContinuousAt (fun ε : ℝ ↦ ε * Real.log (a + c * ε)) 0 :=
      continuousAt_id.mul hlog
    have hlog_const : Filter.Tendsto (fun ε : ℝ ↦ ε * Real.log (a + c * ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) hcont.tendsto
    have hdiff : Filter.Tendsto (fun ε : ℝ ↦ ε * Real.log (a + c * ε) - ε * Real.log ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hlog_const.sub tendsto_mul_log_zero
    refine hdiff.congr' ?_
    have hpos_ac : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a + c * ε :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        (lt_mem_nhds (by simpa using ha : 0 < a + c * 0))
    filter_upwards [self_mem_nhdsWithin, hpos_ac] with ε (hε : 0 < ε) hac
    have hrew : a / ε + c = (a + c * ε) / ε := by field_simp [hε.ne']
    rw [hrew, Real.log_div hac.ne' hε.ne']; ring
  have h12 : Filter.Tendsto
      (fun ε : ℝ ↦ ε * (Real.digamma (a / ε + c) - Real.log (a / ε + c)) +
        ε * Real.log (a / ε + c))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using h1.add h2
  refine h12.congr' ?_
  filter_upwards with ε
  ring

/-- Asymptotic digamma identity $\psi(a/\epsilon + c) + \ln \epsilon \to \ln a$ as
$\epsilon \to 0^+$ for $a > 0$. -/
theorem tendsto_real_digamma_div_add_log {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ Real.digamma (a / ε + c) + Real.log ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log a)) := by
  have hlin : ContinuousAt (fun ε : ℝ ↦ a + c * ε) 0 :=
    continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have hlog : ContinuousAt (fun ε : ℝ ↦ Real.log (a + c * ε)) 0 :=
    ContinuousAt.comp (g := Real.log) (f := fun ε : ℝ ↦ a + c * ε)
      (Real.continuousAt_log (by simpa using ha.ne' : a + c * 0 ≠ 0)) hlin
  have hlog_tend : Filter.Tendsto (fun ε : ℝ ↦ Real.log (a + c * ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log a)) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) hlog.tendsto
  have hpos_ac : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a + c * ε :=
    tendsto_nhdsWithin_of_tendsto_nhds hlin
      (lt_mem_nhds (by simpa using ha : 0 < a + c * 0))
  have hsum : Filter.Tendsto
      (fun ε : ℝ ↦ (Real.digamma (a / ε + c) - Real.log (a / ε + c)) + Real.log (a + c * ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log a)) := by
    simpa using (tendsto_digamma_div_add_log ha c).add hlog_tend
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hpos_ac] with ε (hε : 0 < ε) hac
  have hrew : a / ε + c = (a + c * ε) / ε := by field_simp [hε.ne']
  rw [hrew, Real.log_div hac.ne' hε.ne']; ring

/-- Logarithmic derivative $\partial_{d_j} \ln(\mathrm{summand})$ of the cohomological QDE
integrand with respect to $d_j$ over positive-difference pairs $b > j$, $c < j$, and equivariant
parameters $u_\ell < x_j$ (`Subsection 3.5`, lines 703–715). -/
noncomputable def cohSaddlePointExpr (k n : ℕ) (x : Fin k → ℝ) (u : ℕ → ℝ) (z : ℝ)
    (d : Fin k → ℕ) (j : Fin k) (ε : ℝ) : ℝ :=
  ∑ b ∈ Finset.Ioi j,
      Real.digamma ((x j - x b) / ε + (d j : ℝ) - d b + 1) -
    ∑ c ∈ Finset.Iio j,
      Real.digamma ((x c - x j) / ε + (d c : ℝ) - d j + 1) -
    ∑ l ∈ Finset.range n, Real.digamma ((x j - u l) / ε + (d j : ℝ) + 1) +
    Real.log z - (n : ℝ) * Real.log ε

/-- **Cohomological saddle-point asymptotics for $\mathrm{Gr}(1, n)$ (`Proposition 3.6`,
lines 692–728)**: for $k = 1$ with $u_\ell < x_0$ ($\ell < n$), where $b \in \mathrm{Ioi}\,0 =
\emptyset$ and $c \in \mathrm{Iio}\,0 = \emptyset$, as $\epsilon \to 0^+$ the saddle-point
expression converges to $-\sum_{\ell < n} \ln(x_0 - u_\ell) + \ln z$. -/
theorem tendsto_cohSaddlePointExpr {n : ℕ} {x : Fin 1 → ℝ}
    {u : ℕ → ℝ} (hu : ∀ l ∈ Finset.range n, u l < x 0)
    (z : ℝ) (d : Fin 1 → ℕ) :
    Filter.Tendsto (cohSaddlePointExpr 1 n x u z d 0) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (- ∑ l ∈ Finset.range n, Real.log (x 0 - u l) + Real.log z)) := by
  have hl_lim : Filter.Tendsto (fun ε : ℝ ↦ ∑ l ∈ Finset.range n,
      (Real.digamma ((x 0 - u l) / ε + (d 0 : ℝ) + 1) + Real.log ε))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ l ∈ Finset.range n, Real.log (x 0 - u l))) := by
    refine tendsto_sum_finset (Finset.range n) fun l hl ↦ ?_
    have hrew : ∀ ε : ℝ, (x 0 - u l) / ε + (d 0 : ℝ) + 1 =
        (x 0 - u l) / ε + ((d 0 : ℝ) + 1) := fun _ ↦ by ring
    simp_rw [hrew]
    exact tendsto_real_digamma_div_add_log (sub_pos.mpr (hu l hl)) _
  have hcomb := hl_lim.neg.add (tendsto_const_nhds (x := Real.log z))
  refine hcomb.congr fun ε ↦ ?_
  have hIoi : Finset.Ioi (0 : Fin 1) = ∅ := by ext i; fin_cases i; simp
  have hIio : Finset.Iio (0 : Fin 1) = ∅ := by ext i; fin_cases i; simp
  simp only [cohSaddlePointExpr, hIoi, hIio, Finset.sum_empty, sub_zero, zero_sub,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-! ### Complex Saddle-Point Asymptotics and Implication (`Proposition 3.6`, lines 692–728) -/

private lemma tendsto_add_ofReal_mul (w : ℂ) (c : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ w + ((c * ε : ℝ) : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds w) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ w + ((c * ε : ℝ) : ℂ)) 0 :=
    (continuous_const.add
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).continuousAt
  simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) hc.tendsto

/-- Complex sectorial digamma asymptotic $\psi(w/\epsilon + c) - \ln(w/\epsilon + c) \to 0$ as
$\epsilon \to 0^+$ for $w \in \mathbb{C} \setminus (-\infty, 0]$ and $c \in \mathbb{R}$. -/
theorem tendsto_complex_digamma_div_add_sub_log {w : ℂ} (hw : w ∈ Complex.slitPlane) (c : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ Complex.digamma (w / (ε : ℂ) + (c : ℂ)) -
        Complex.log (w / (ε : ℂ) + (c : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have harg_lt : |w.arg| < Real.pi :=
    abs_lt.mpr ⟨Complex.neg_pi_lt_arg w, Complex.arg_lt_pi_iff.mpr (hw.imp le_of_lt id)⟩
  let δ : ℝ := (Real.pi - |w.arg|) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hδπ : δ < Real.pi := by dsimp only [δ]; have := abs_nonneg w.arg; linarith [Real.pi_pos]
  have harg_lt' : |w.arg| < Real.pi - δ := by dsimp only [δ]; linarith
  let f : ℝ → ℂ := fun ε ↦ w + ((c * ε : ℝ) : ℂ)
  have hf_tend : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds w) :=
    tendsto_add_ofReal_mul w c
  have harg_tend : Filter.Tendsto (fun ε : ℝ ↦ |(f ε).arg|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds |w.arg|) :=
    (continuous_abs.continuousAt.comp (Complex.continuousAt_arg hw)).tendsto.comp hf_tend
  have hev_arg : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |(w / (ε : ℂ) + (c : ℂ)).arg| ≤ Real.pi - δ := by
    filter_upwards [self_mem_nhdsWithin, harg_tend (gt_mem_nhds harg_lt')] with ε (hε : 0 < ε) hlt
    have hrew : w / (ε : ℂ) + (c : ℂ) = ((ε⁻¹ : ℝ) : ℂ) * f ε := by
      simp only [f, Complex.ofReal_inv, Complex.ofReal_mul]
      field_simp [Complex.ofReal_ne_zero.mpr hε.ne']
    rw [hrew, Complex.arg_real_mul (f ε) (inv_pos.mpr hε)]
    exact hlt.le
  have hbound : Filter.Tendsto
      (fun ε : ℝ ↦ (1 + 4 / (1 - Real.cos δ) ^ 2) / ‖w / (ε : ℂ) + (c : ℂ)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hf_cont : Continuous f :=
      continuous_const.add (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
    have hcont_div : ContinuousAt
        (fun ε : ℝ ↦ (1 + 4 / (1 - Real.cos δ) ^ 2) * (ε / ‖f ε‖)) 0 :=
      continuousAt_const.mul
        (continuousAt_id.div hf_cont.continuousAt.norm (by simpa [f] using hw0))
    have h0 : Filter.Tendsto
        (fun ε : ℝ ↦ (1 + 4 / (1 - Real.cos δ) ^ 2) * (ε / ‖f ε‖))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) hcont_div.tendsto
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hrew : w / (ε : ℂ) + (c : ℂ) = ((ε⁻¹ : ℝ) : ℂ) * f ε := by
      simp only [f, Complex.ofReal_inv, Complex.ofReal_mul]
      field_simp [Complex.ofReal_ne_zero.mpr hε.ne']
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    field_simp [hε.ne']
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hev_arg] with ε harg
  rw [norm_norm]
  exact Complex.norm_digamma_sub_log_le_of_abs_arg_le hδ hδπ harg

/-- Complex digamma asymptotic $\psi(w/\epsilon + c) + \ln \epsilon \to \ln w$ as
$\epsilon \to 0^+$ for $w \in \mathbb{C} \setminus (-\infty, 0]$ and $c \in \mathbb{R}$. -/
theorem tendsto_complex_digamma_div_add_log {w : ℂ} (hw : w ∈ Complex.slitPlane) (c : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ Complex.digamma (w / (ε : ℂ) + (c : ℂ)) + (Real.log ε : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.log w)) := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  let f : ℝ → ℂ := fun ε ↦ w + ((c * ε : ℝ) : ℂ)
  have hf_tend : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds w) :=
    tendsto_add_ofReal_mul w c
  have hlog_tend : Filter.Tendsto (fun ε : ℝ ↦ Complex.log (f ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.log w)) :=
    (continuousAt_clog hw).tendsto.comp hf_tend
  have hsum : Filter.Tendsto
      (fun ε : ℝ ↦ (Complex.digamma (w / (ε : ℂ) + (c : ℂ)) -
        Complex.log (w / (ε : ℂ) + (c : ℂ))) + Complex.log (f ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.log w)) := by
    simpa using (tendsto_complex_digamma_div_add_sub_log hw c).add hlog_tend
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hf_tend (isOpen_ne.mem_nhds hw0)] with
    ε (hε : 0 < ε) hf_ne
  have hrew : w / (ε : ℂ) + (c : ℂ) = ((ε⁻¹ : ℝ) : ℂ) * f ε := by
    simp only [f, Complex.ofReal_inv, Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hε.ne']
  rw [hrew, Complex.log_ofReal_mul (inv_pos.mpr hε) hf_ne, Real.log_inv, Complex.ofReal_neg]
  ring

/-- Complex logarithmic derivative $\partial_{d_j} \ln(\mathrm{summand})$ of the cohomological
QDE integrand (`Subsection 3.5`, lines 703–715). -/
noncomputable def cohComplexSaddlePointExpr (k n : ℕ) (x : Fin k → ℂ) (u : ℕ → ℂ) (z : ℂ)
    (d : Fin k → ℕ) (j : Fin k) (ε : ℝ) : ℂ :=
  ∑ b ∈ Finset.univ.filter (· ≠ j),
      Complex.digamma ((x j - x b) / (ε : ℂ) + ((d j : ℤ) - (d b : ℤ) + 1 : ℤ)) -
    ∑ c ∈ Finset.univ.filter (· ≠ j),
      Complex.digamma ((x c - x j) / (ε : ℂ) + ((d c : ℤ) - (d j : ℤ) + 1 : ℤ)) -
    ∑ l ∈ Finset.range n,
      Complex.digamma ((x j - u l) / (ε : ℂ) + ((d j + 1 : ℕ) : ℂ)) +
    Complex.log z - (n : ℂ) * (Real.log ε : ℂ)

/-- **Complex cohomological saddle-point asymptotics (`Proposition 3.6`, lines 692–728)**:
when $x_b - x_c \in \mathbb{C} \setminus (-\infty, 0]$ ($b \neq c$) and
$x_j - u_\ell \in \mathbb{C} \setminus (-\infty, 0]$ ($\ell < n$), as $\epsilon \to 0^+$ the
complex saddle-point expression converges to
$\sum_{b \neq j} \ln(x_j - x_b) - \sum_{c \neq j} \ln(x_c - x_j) -
\sum_{\ell < n} \ln(x_j - u_\ell) + \ln z$. -/
theorem tendsto_cohComplexSaddlePointExpr {k n : ℕ} {x : Fin k → ℂ}
    (hx : ∀ b c : Fin k, b ≠ c → (x b - x c) ∈ Complex.slitPlane)
    {u : ℕ → ℂ} (hu : ∀ j : Fin k, ∀ l ∈ Finset.range n, (x j - u l) ∈ Complex.slitPlane)
    (z : ℂ) (d : Fin k → ℕ) (j : Fin k) :
    Filter.Tendsto (cohComplexSaddlePointExpr k n x u z d j) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ b ∈ Finset.univ.filter (· ≠ j), Complex.log (x j - x b) -
        ∑ c ∈ Finset.univ.filter (· ≠ j), Complex.log (x c - x j) -
        ∑ l ∈ Finset.range n, Complex.log (x j - u l) + Complex.log z)) := by
  let S : Finset (Fin k) := Finset.univ.filter (· ≠ j)
  have hb_lim : Filter.Tendsto (fun ε : ℝ ↦ ∑ b ∈ S,
      (Complex.digamma ((x j - x b) / (ε : ℂ) + ((d j : ℤ) - (d b : ℤ) + 1 : ℤ)) +
        (Real.log ε : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ b ∈ S, Complex.log (x j - x b))) := by
    refine tendsto_sum_finset S fun b hb ↦ ?_
    have hne : b ≠ j := (Finset.mem_filter.mp hb).2
    have hcast : ∀ ε : ℝ, (x j - x b) / (ε : ℂ) + ((d j : ℤ) - (d b : ℤ) + 1 : ℤ) =
        (x j - x b) / (ε : ℂ) + (((d j : ℝ) - (d b : ℝ) + 1 : ℝ) : ℂ) := fun _ ↦ by
      push_cast; ring
    simp_rw [hcast]
    exact tendsto_complex_digamma_div_add_log (hx j b hne.symm) _
  have hc_lim : Filter.Tendsto (fun ε : ℝ ↦ ∑ c ∈ S,
      (Complex.digamma ((x c - x j) / (ε : ℂ) + ((d c : ℤ) - (d j : ℤ) + 1 : ℤ)) +
        (Real.log ε : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ c ∈ S, Complex.log (x c - x j))) := by
    refine tendsto_sum_finset S fun c hc ↦ ?_
    have hne : c ≠ j := (Finset.mem_filter.mp hc).2
    have hcast : ∀ ε : ℝ, (x c - x j) / (ε : ℂ) + ((d c : ℤ) - (d j : ℤ) + 1 : ℤ) =
        (x c - x j) / (ε : ℂ) + (((d c : ℝ) - (d j : ℝ) + 1 : ℝ) : ℂ) := fun _ ↦ by
      push_cast; ring
    simp_rw [hcast]
    exact tendsto_complex_digamma_div_add_log (hx c j hne) _
  have hl_lim : Filter.Tendsto (fun ε : ℝ ↦ ∑ l ∈ Finset.range n,
      (Complex.digamma ((x j - u l) / (ε : ℂ) + ((d j + 1 : ℕ) : ℂ)) + (Real.log ε : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ l ∈ Finset.range n, Complex.log (x j - u l))) := by
    refine tendsto_sum_finset (Finset.range n) fun l hl ↦ ?_
    have hcast : ∀ ε : ℝ, (x j - u l) / (ε : ℂ) + ((d j + 1 : ℕ) : ℂ) =
        (x j - u l) / (ε : ℂ) + (((d j : ℝ) + 1 : ℝ) : ℂ) := fun _ ↦ by
      push_cast; ring
    simp_rw [hcast]
    exact tendsto_complex_digamma_div_add_log (hu j l hl) _
  have hcomb := ((hb_lim.sub hc_lim).sub hl_lim).add (tendsto_const_nhds (x := Complex.log z))
  refine hcomb.congr fun ε ↦ ?_
  simp only [cohComplexSaddlePointExpr, S, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  ring

/-- Complex saddle-point logarithmic equation implies `CohBetheEq` in $\mathbb{C}$
(`Subsection 3.5`, lines 721–723). -/
theorem cohBetheEq_of_complex_saddlePoint {k n : ℕ} {x : Fin k → ℂ}
    (hx : Function.Injective x) {u : ℕ → ℂ}
    (hu : ∀ j : Fin k, ∀ l ∈ Finset.range n, x j - u l ≠ 0) {z : ℂ} (hz : z ≠ 0)
    (hsaddle : ∀ j : Fin k,
      ∑ b ∈ Finset.univ.filter (· ≠ j), Complex.log (x j - x b) -
        ∑ c ∈ Finset.univ.filter (· ≠ j), Complex.log (x c - x j) -
        ∑ l ∈ Finset.range n, Complex.log (x j - u l) + Complex.log z = 0) :
    CohBetheEq k n x u z := by
  intro j
  have hexp := congrArg Complex.exp (hsaddle j)
  rw [Complex.exp_zero, Complex.exp_add, Complex.exp_sub, Complex.exp_sub,
    Complex.exp_sum, Complex.exp_sum, Complex.exp_sum, Complex.exp_log hz] at hexp
  have hlog_b : ∏ b ∈ Finset.univ.filter (· ≠ j), Complex.exp (Complex.log (x j - x b)) =
      ∏ b ∈ Finset.univ.filter (· ≠ j), (x j - x b) :=
    Finset.prod_congr rfl fun b hb ↦ Complex.exp_log
      (sub_ne_zero.mpr (hx.ne (Finset.mem_filter.mp hb).2.symm))
  have hlog_c : ∏ c ∈ Finset.univ.filter (· ≠ j), Complex.exp (Complex.log (x c - x j)) =
      ∏ c ∈ Finset.univ.filter (· ≠ j), (x c - x j) :=
    Finset.prod_congr rfl fun c hc ↦ Complex.exp_log
      (sub_ne_zero.mpr (hx.ne (Finset.mem_filter.mp hc).2))
  have hlog_l : ∏ l ∈ Finset.range n, Complex.exp (Complex.log (x j - u l)) =
      ∏ l ∈ Finset.range n, (x j - u l) :=
    Finset.prod_congr rfl fun l hl ↦ Complex.exp_log (hu j l hl)
  rw [hlog_b, hlog_c, hlog_l] at hexp
  have hc_ne : ∏ c ∈ Finset.univ.filter (· ≠ j), (x c - x j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c hc ↦ sub_ne_zero.mpr (hx.ne (Finset.mem_filter.mp hc).2)
  have hl_ne : ∏ l ∈ Finset.range n, (x j - u l) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl ↦ hu j l hl
  have hsign : ∏ b ∈ Finset.univ.filter (· ≠ j), (x j - x b) =
      (-1 : ℂ) ^ (k - 1) * ∏ c ∈ Finset.univ.filter (· ≠ j), (x c - x j) := by
    have herase : Finset.univ.filter (· ≠ j) = Finset.univ.erase j := by ext b; simp
    rw [herase, Finset.prod_congr rfl (fun b _ ↦ show x j - x b = (-1 : ℂ) * (x b - x j) by ring),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  rw [hsign, mul_div_cancel_right₀ _ hc_ne] at hexp
  exact mul_right_cancel₀ (inv_ne_zero hl_ne) (by
    rw [← div_eq_mul_inv, div_self hl_ne, mul_right_comm]; exact hexp.symm)

/-- **Cohomological Bethe equations from complex saddle-point limit (`Proposition 3.6`,
lines 692–728)**: if the complex saddle-point logarithmic derivative converges to $0$ as
$\epsilon \to 0^+$ for all $j \in \mathrm{Fin}\,k$, then `CohBetheEq k n x u z` holds. -/
theorem cohBetheEq_of_saddlePoint_limit {k n : ℕ} {x : Fin k → ℂ}
    (hx : ∀ b c : Fin k, b ≠ c → (x b - x c) ∈ Complex.slitPlane)
    {u : ℕ → ℂ} (hu : ∀ j : Fin k, ∀ l ∈ Finset.range n, (x j - u l) ∈ Complex.slitPlane)
    {z : ℂ} (hz : z ≠ 0) {d : Fin k → ℕ}
    (hsaddle : ∀ j : Fin k,
      Filter.Tendsto (cohComplexSaddlePointExpr k n x u z d j)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    CohBetheEq k n x u z := by
  have hx_inj : Function.Injective x := fun b c h ↦ by
    by_contra hne
    exact Complex.slitPlane_ne_zero (hx b c hne) (sub_eq_zero.mpr h)
  have hu_ne : ∀ j : Fin k, ∀ l ∈ Finset.range n, x j - u l ≠ 0 :=
    fun j l hl ↦ Complex.slitPlane_ne_zero (hu j l hl)
  refine cohBetheEq_of_complex_saddlePoint hx_inj hu_ne hz fun j ↦ ?_
  exact tendsto_nhds_unique (tendsto_cohComplexSaddlePointExpr hx hu z d j) (hsaddle j)

/-! ### Subsection 3.5: Cohomological Bethe Vectors and Eigenvector Property -/

/-- Explicit $k \times k$ factorial Schur alternant matrix with $(p, i)$ entry
$(x_p \mid u)^{\lambda_i + k - 1 - i}$ (`Subsection 3.5`, eq. `(\ref{factschur})`),
identifying `cohAlternantMat` with `factAlternantMat`. -/
abbrev cohAlternantMat {R : Type*} [CommRing R] (k : ℕ) (x : Fin k → R) (u : ℕ → R)
    (lam : YoungDiagram) : Matrix (Fin k) (Fin k) R :=
  factAlternantMat k x u lam

/-- Bialternant ratio $s_\lambda(\mathbf{x}; \mathbf{u}) = \det M_\lambda(\mathbf{x}; \mathbf{u}) /
\prod_{i < j} (x_i - x_j)$ (`Subsection 3.5`). -/
noncomputable def factSchurDet {K : Type*} [Field K] (k : ℕ) (lam : YoungDiagram)
    (x : Fin k → K) (u : ℕ → K) : K :=
  (cohAlternantMat k x u lam).det / vandermondeDesc k x

/-- For injective $\mathbf{x}$, the bialternant ratio `factSchurDet k lam x u` equals the
evaluated factorial Schur polynomial `evalFactSchur k lam x u` (`Subsection 3.5`). -/
theorem factSchurDet_eq_evalFactSchur {K : Type*} [Field K] (k : ℕ) (lam : YoungDiagram)
    {x : Fin k → K} (hx : Function.Injective x) (u : ℕ → K) :
    factSchurDet k lam x u = evalFactSchur k lam x u :=
  (evalFactSchur_eq_det_div k lam hx u).symm

/-- Off-shell cohomological Bethe vector $\psi^{\mathrm{off}}(\mathbf{x}) =
\sum_{\lambda \subseteq k \times (n - k)} s_\lambda(\mathbf{x}; \mathbf{u})\,\sigma_\lambda$
(`Subsection 3.5`, line 730). -/
noncomputable def cohOffShellBetheVector {R : Type*} [CommRing R] (k n : ℕ)
    (x : Fin k → R) (u : ℕ → R) (lam : YoungDiagram.BoxDiagram k (n - k)) : R :=
  evalFactSchur k lam.1 x u

/-- Evaluates `cohOffShellBetheVector` at `lam`. -/
@[simp] theorem cohOffShellBetheVector_apply {R : Type*} [CommRing R] (k n : ℕ)
    (x : Fin k → R) (u : ℕ → R) (lam : YoungDiagram.BoxDiagram k (n - k)) :
    cohOffShellBetheVector k n x u lam = evalFactSchur k lam.1 x u :=
  (rfl)

/-- Expresses `cohOffShellBetheVector` in terms of the bialternant ratio `factSchurDet` when
$\mathbf{x}$ is injective. -/
theorem cohOffShellBetheVector_eq_factSchurDet {K : Type*} [Field K] (k n : ℕ)
    {x : Fin k → K} (hx : Function.Injective x) (u : ℕ → K)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    cohOffShellBetheVector k n x u lam = factSchurDet k lam.1 x u :=
  (factSchurDet_eq_evalFactSchur k lam.1 hx u).symm

/-- Matrix of the cohomological quantum multiplication operator $M^C(z)$ in the Schubert basis
(`Subsection 3.5`, line 733). -/
def cohQuantumMultMat {R : Type*} [CommRing R] (k n : ℕ) (hk : k ≤ n) (u : ℕ → R) (z : R) :
    Matrix (YoungDiagram.BoxDiagram k (n - k)) (YoungDiagram.BoxDiagram k (n - k)) R :=
  Matrix.of fun lam μ ↦
    (if lam ∈ addBoxShapes k (n - k) μ then 1 else 0) +
      (if lam = μ then ∑ i : Fin k, u (subsetEmb hk μ i : ℕ) else 0) +
      (if lam ∈ rimRemoveShapes k (n - k) μ then z else 0)

private lemma det_updateCol_sub_sum {R : Type*} [CommRing R] (k : ℕ) (M : Matrix (Fin k) (Fin k) R)
    (a b : Fin k → R) :
    (∑ m : Fin k, (M.updateCol m (fun p ↦ (a p - b m) * M p m)).det) =
      (∑ p : Fin k, a p - ∑ m : Fin k, b m) * M.det := by
  simp_rw [Matrix.det_apply]
  have hterm : ∀ (m : Fin k) (σ : Equiv.Perm (Fin k)),
      Equiv.Perm.sign σ • ∏ i : Fin k, M.updateCol m (fun p ↦ (a p - b m) * M p m) (σ i) i =
        (a (σ m) - b m) * (Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i) := fun m σ ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ M (σ i) i) (Finset.mem_univ m)]
    have hrest : (∏ i ∈ Finset.univ.erase m,
        M.updateCol m (fun p ↦ (a p - b m) * M p m) (σ i) i) =
        ∏ i ∈ Finset.univ.erase m, M (σ i) i :=
      Finset.prod_congr rfl fun i hi ↦ Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)
    rw [Matrix.updateCol_self, hrest, mul_assoc (a (σ m) - b m),
      mul_smul_comm (Equiv.Perm.sign σ) (a (σ m) - b m)]
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [← Finset.sum_mul, Finset.sum_sub_distrib, Equiv.sum_comp σ a]

private def ValidAddIdx {k m : ℕ} (μ : YoungDiagram.BoxDiagram k m) (idx : Fin k) : Prop :=
  μ.1.rowLen idx.val < m ∧ (1 ≤ idx.val → μ.1.rowLen idx.val < μ.1.rowLen (idx.val - 1))

private noncomputable instance instDecidableValidAddIdx {k m : ℕ}
    (μ : YoungDiagram.BoxDiagram k m) : DecidablePred (ValidAddIdx μ) :=
  fun _ ↦ Classical.dec _

private lemma antitone_incRow {k m : ℕ} (μ : YoungDiagram.BoxDiagram k m) (idx : Fin k)
    (h : ValidAddIdx μ idx) :
    Antitone (fun i : Fin k ↦ if i = idx then μ.1.rowLen idx.val + 1 else μ.1.rowLen i.val) := by
  intro i j hij
  dsimp only; by_cases hi : i = idx <;> by_cases hj : j = idx
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceIte]
    have hidx_le : idx.val ≤ j.val := by rw [← hi]; exact Fin.le_def.mp hij
    exact (μ.1.rowLen_anti idx.val j.val hidx_le).trans (Nat.le_succ _)
  · simp only [hi, hj, ↓reduceIte]
    rw [hj] at hij
    have hilt : i.val < idx.val := lt_of_le_of_ne (Fin.le_def.mp hij) (Fin.val_ne_of_ne hi)
    have hpos : 1 ≤ idx.val := by omega
    have := h.2 hpos
    have := μ.1.rowLen_anti i.val (idx.val - 1) (by omega)
    omega
  · simp only [hi, hj, ↓reduceIte]; exact μ.1.rowLen_anti i.val j.val hij

private def incRowDiagram {k m : ℕ} (μ : YoungDiagram.BoxDiagram k m) (idx : Fin k)
    (h : ValidAddIdx μ idx) : YoungDiagram.BoxDiagram k m :=
  ⟨YoungDiagram.ofRowLensFin
    (fun i : Fin k ↦ if i = idx then μ.1.rowLen idx.val + 1 else μ.1.rowLen i.val)
    (antitone_incRow μ idx h),
   YoungDiagram.fitsInBox_iff.mpr ⟨YoungDiagram.colLen_zero_ofRowLensFin_le _ _, by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl).trans_le (Nat.zero_le m)
      · have h0 := YoungDiagram.rowLen_ofRowLensFin
          (fun i : Fin k ↦ if i = idx then μ.1.rowLen idx.val + 1 else μ.1.rowLen i.val)
          (antitone_incRow μ idx h) ⟨0, hk⟩
        dsimp only at h0; rw [h0]; split_ifs with h0idx
        · subst h0idx; exact Nat.succ_le_of_lt h.1
        · exact μ.rowLen_le 0⟩⟩

private lemma rowLen_incRowDiagram {k m : ℕ} (μ : YoungDiagram.BoxDiagram k m) (idx : Fin k)
    (h : ValidAddIdx μ idx) (i : ℕ) :
    (incRowDiagram μ idx h).1.rowLen i =
      if hi : i < k then
        (if (⟨i, hi⟩ : Fin k) = idx then μ.1.rowLen idx.val + 1 else μ.1.rowLen i)
      else 0 := by
  change (YoungDiagram.ofRowLensFin _ (antitone_incRow μ idx h)).rowLen i = _
  split_ifs with hi hEq
  · rw [YoungDiagram.rowLen_ofRowLensFin _ (antitone_incRow μ idx h) ⟨i, hi⟩]; simp [hEq]
  · rw [YoungDiagram.rowLen_ofRowLensFin _ (antitone_incRow μ idx h) ⟨i, hi⟩]; simp [hEq]
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)

private def addBoxShapes_equiv_validIdx {k m : ℕ} (μ : YoungDiagram.BoxDiagram k m) :
    {idx : Fin k // ValidAddIdx μ idx} ≃ addBoxShapes k m μ where
  toFun idx := ⟨incRowDiagram μ idx.1 idx.2, mem_addBoxShapes_iff.mpr ⟨
    YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
      rw [rowLen_incRowDiagram]; split_ifs with hi hEq
      · have hi_eq : i = idx.1.val := congrArg Fin.val hEq
        rw [hi_eq]; exact Nat.le_succ _
      · exact le_rfl
      · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (μ.colLen_zero_le.trans (Nat.not_lt.mp hi))],
    by
      have hk : 0 < k := idx.1.pos
      rw [YoungDiagram.card_eq_sum_range_rowLen (incRowDiagram μ idx.1 idx.2).1
          (incRowDiagram μ idx.1 idx.2).colLen_zero_le,
        YoungDiagram.card_eq_sum_range_rowLen μ.1 μ.colLen_zero_le,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr idx.1.isLt),
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr idx.1.isLt)]
      have hself : (incRowDiagram μ idx.1 idx.2).1.rowLen idx.1.val =
          μ.1.rowLen idx.1.val + 1 := by
        simp only [rowLen_incRowDiagram, idx.1.isLt, ↓reduceDIte, ↓reduceIte]
      have hrest : ∑ i ∈ (Finset.range k).erase idx.1.val,
          (incRowDiagram μ idx.1 idx.2).1.rowLen i =
          ∑ i ∈ (Finset.range k).erase idx.1.val, μ.1.rowLen i :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hik := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
          have hne := Finset.ne_of_mem_erase hi
          simp only [rowLen_incRowDiagram, hik, ↓reduceDIte,
            ite_eq_right_iff.mpr (fun (hEq : (⟨i, hik⟩ : Fin k) = idx.1) ↦
              absurd (congrArg Fin.val hEq) hne)]
      rw [hself, hrest]; omega⟩⟩
  invFun lam := by
    obtain ⟨hle, hcard⟩ := mem_addBoxShapes_iff.mp lam.2
    have hne : μ.1 ≠ lam.1.1 := fun h ↦ by rw [h] at hcard; omega
    have hex : ∃ i : Fin k, μ.1.rowLen i.val < lam.1.1.rowLen i.val := by
      by_contra hall; push Not at hall
      refine hne (YoungDiagram.rowLen_injective (funext fun i ↦ le_antisymm
        (YoungDiagram.rowLen_le_of_le hle i) ?_))
      by_cases hik : i < k
      · exact hall ⟨i, hik⟩
      · have h0 : lam.1.1.rowLen i = 0 :=
          YoungDiagram.rowLen_eq_zero_of_colLen_le (lam.1.colLen_zero_le.trans (Nat.not_lt.mp hik))
        rw [h0]; exact Nat.zero_le _
    classical
    let S := Finset.univ.filter fun i : Fin k ↦ μ.1.rowLen i.val < lam.1.1.rowLen i.val
    have hexS : S.Nonempty :=
      let ⟨i, hi⟩ := hex
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let idx := S.min' hexS
    have hidx_lt : μ.1.rowLen idx.val < lam.1.1.rowLen idx.val :=
      (Finset.mem_filter.mp (Finset.min'_mem S hexS)).2
    refine ⟨idx, ⟨lt_of_lt_of_le hidx_lt (lam.1.rowLen_le idx.val), fun hpos ↦ ?_⟩⟩
    have hprev_eq : lam.1.1.rowLen (idx.val - 1) = μ.1.rowLen (idx.val - 1) := by
      refine le_antisymm ?_ (YoungDiagram.rowLen_le_of_le hle _)
      by_contra hgt
      have hmem : (⟨idx.val - 1, by omega⟩ : Fin k) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hgt⟩
      have hle' := Finset.min'_le S _ hmem
      have : idx.val ≤ idx.val - 1 := hle'
      omega
    have hanti := lam.1.1.rowLen_anti (idx.val - 1) idx.val (by omega)
    omega
  left_inv idx := by
    apply Subtype.ext; apply Fin.ext
    classical
    let S := Finset.univ.filter fun i : Fin k ↦
      μ.1.rowLen i.val < (incRowDiagram μ idx.1 idx.2).1.rowLen i.val
    have hex : S.Nonempty :=
      ⟨idx.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [rowLen_incRowDiagram, idx.1.isLt, ↓reduceDIte, ↓reduceIte]; omega⟩⟩
    have hmem := (Finset.mem_filter.mp (Finset.min'_mem S hex)).2
    rw [rowLen_incRowDiagram] at hmem
    by_cases heq : S.min' hex = idx.1
    · exact congrArg Fin.val heq
    · simp only [(S.min' hex).isLt, ↓reduceDIte,
        ite_eq_right_iff.mpr (fun h ↦ absurd h heq)] at hmem
      omega
  right_inv lam := by
    apply Subtype.ext; apply Subtype.ext
    obtain ⟨hle, hcard⟩ := mem_addBoxShapes_iff.mp lam.2
    have hk : 0 < k := by
      by_contra hk0; have hk_eq : k = 0 := by omega
      have hμ0 : μ.1.colLen 0 = 0 := Nat.le_zero.mp (hk_eq ▸ μ.colLen_zero_le)
      have hlam0 : lam.1.1.colLen 0 = 0 := Nat.le_zero.mp (hk_eq ▸ lam.1.colLen_zero_le)
      have hc1 := YoungDiagram.card_eq_sum_range_rowLen μ.1 hμ0.le
      have hc2 := YoungDiagram.card_eq_sum_range_rowLen lam.1.1 hlam0.le
      rw [Finset.range_zero, Finset.sum_empty] at hc1 hc2
      omega
    have hex : ∃ i : Fin k, μ.1.rowLen i.val < lam.1.1.rowLen i.val := by
      by_contra hall; push Not at hall
      have hμl : μ.1 = lam.1.1 := YoungDiagram.rowLen_injective (funext fun i ↦ le_antisymm
        (YoungDiagram.rowLen_le_of_le hle i) (if hik : i < k then hall ⟨i, hik⟩ else by
          have h0 : lam.1.1.rowLen i = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le
            (lam.1.colLen_zero_le.trans (Nat.not_lt.mp hik))
          rw [h0]; exact Nat.zero_le _))
      rw [hμl] at hcard; omega
    classical
    let S := Finset.univ.filter fun i : Fin k ↦ μ.1.rowLen i.val < lam.1.1.rowLen i.val
    have hexS : S.Nonempty :=
      let ⟨i, hi⟩ := hex
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let idx := S.min' hexS
    have hidx_lt : μ.1.rowLen idx.val < lam.1.1.rowLen idx.val :=
      (Finset.mem_filter.mp (Finset.min'_mem S hexS)).2
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_incRowDiagram]
    by_cases hik : i < k
    · simp only [hik, ↓reduceDIte]
      by_cases heq : (⟨i, hik⟩ : Fin k) = idx
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
        have hi_eq : i = idx.val := congrArg Fin.val heq
        subst hi_eq
        rw [YoungDiagram.card_eq_sum_range_rowLen lam.1.1 lam.1.colLen_zero_le,
          YoungDiagram.card_eq_sum_range_rowLen μ.1 μ.colLen_zero_le,
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr idx.isLt),
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr idx.isLt)] at hcard
        have hrest : ∑ x ∈ (Finset.range k).erase idx.val, μ.1.rowLen x ≤
            ∑ x ∈ (Finset.range k).erase idx.val, lam.1.1.rowLen x :=
          Finset.sum_le_sum fun x _ ↦ YoungDiagram.rowLen_le_of_le hle x
        change μ.1.rowLen idx.val + 1 = lam.1.1.rowLen idx.val
        linarith
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
        refine le_antisymm (YoungDiagram.rowLen_le_of_le hle i) ?_
        by_contra hgt
        rw [YoungDiagram.card_eq_sum_range_rowLen lam.1.1 lam.1.colLen_zero_le,
          YoungDiagram.card_eq_sum_range_rowLen μ.1 μ.colLen_zero_le,
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr idx.isLt),
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr idx.isLt),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
            ⟨fun h ↦ heq (Fin.ext h), Finset.mem_range.mpr hik⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
            ⟨fun h ↦ heq (Fin.ext h), Finset.mem_range.mpr hik⟩)] at hcard
        dsimp only at hcard
        have hrest : ∑ j ∈ ((Finset.range k).erase idx.val).erase i, μ.1.rowLen j ≤
            ∑ j ∈ ((Finset.range k).erase idx.val).erase i, lam.1.1.rowLen j :=
          Finset.sum_le_sum fun j _ ↦ YoungDiagram.rowLen_le_of_le hle j
        linarith
    · simp only [hik, ↓reduceDIte]
      exact (YoungDiagram.rowLen_eq_zero_of_colLen_le
        (lam.1.colLen_zero_le.trans (Nat.not_lt.mp hik))).symm

private lemma rimRemoveShapes_cases {k m : ℕ} (hk1 : 1 ≤ k) (μ : YoungDiagram.BoxDiagram k m) :
    (μ.1.rowLen 0 = m ∧ (k = 1 ∨ 1 ≤ μ.1.rowLen (k - 1)) →
      rimRemoveShapes k m μ = {⟨stripFirstRowCol μ.1, fitsInBox_stripFirstRowCol μ.2⟩}) ∧
    (¬ (μ.1.rowLen 0 = m ∧ (k = 1 ∨ 1 ≤ μ.1.rowLen (k - 1))) →
      rimRemoveShapes k m μ = ∅) := by
  refine ⟨fun ⟨heq, hlast⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · have hk : 1 ≤ k := hk1
    ext ν; simp only [mem_rimRemoveShapes_iff, Finset.mem_singleton]
    have hsum_μ : μ.1.card = m + ∑ j ∈ Finset.range (k - 1), μ.1.rowLen (j + 1) := by
      rw [YoungDiagram.card_eq_sum_range_rowLen μ.1 μ.colLen_zero_le,
        ← Finset.sum_range_add_sum_Ico _ hk, Finset.sum_range_one, heq,
        Finset.sum_Ico_eq_sum_range]
      simp [Nat.add_comm]
    have hμ_k : μ.1.rowLen k = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le μ.colLen_zero_le
    have hsum_shift : (∑ j ∈ Finset.range (k - 1), (μ.1.rowLen (j + 1) - 1)) + (k - 1) =
        ∑ j ∈ Finset.range (k - 1), μ.1.rowLen (j + 1) := by
      have h1 : k - 1 = ∑ _ ∈ Finset.range (k - 1), 1 := by simp
      calc (∑ j ∈ Finset.range (k - 1), (μ.1.rowLen (j + 1) - 1)) + (k - 1)
          = ∑ j ∈ Finset.range (k - 1), ((μ.1.rowLen (j + 1) - 1) + 1) := by
            conv_lhs => rhs; rw [h1]
            rw [← Finset.sum_add_distrib]
        _ = ∑ j ∈ Finset.range (k - 1), μ.1.rowLen (j + 1) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rcases hlast with rfl | h1'
            · simp at hj
            · have hjlt := Finset.mem_range.mp hj
              have := (μ.1.rowLen_anti (j + 1) (k - 1) (by omega)).trans' h1'; omega
    have hrange_k : Finset.range k = Finset.range ((k - 1) + 1) :=
      congrArg Finset.range (by omega)
    have hsum_k : (∑ j ∈ Finset.range k, (μ.1.rowLen (j + 1) - 1)) =
        ∑ j ∈ Finset.range (k - 1), (μ.1.rowLen (j + 1) - 1) := by
      rw [hrange_k, Finset.sum_range_succ, show k - 1 + 1 = k by omega, hμ_k]; simp
    constructor
    · rintro ⟨hcard, hrows⟩
      apply Subtype.ext; refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      rw [rowLen_stripFirstRowCol]
      by_cases hik : i < k
      · rw [YoungDiagram.card_eq_sum_range_rowLen ν.1 ν.colLen_zero_le, hsum_μ, ← hsum_shift,
          ← hsum_k] at hcard
        have hle_sum : ∑ j ∈ Finset.range k, (μ.1.rowLen (j + 1) - 1) ≤
            ∑ j ∈ Finset.range k, ν.1.rowLen j :=
          Finset.sum_le_sum fun j hj ↦ (hrows j (Finset.mem_range.mp hj)).1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hik),
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hik)] at hcard
        have hrest : ∑ j ∈ (Finset.range k).erase i, (μ.1.rowLen (j + 1) - 1) ≤
            ∑ j ∈ (Finset.range k).erase i, ν.1.rowLen j :=
          Finset.sum_le_sum fun j hj ↦
            (hrows j (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))).1
        have := (hrows i hik).1; omega
      · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (ν.colLen_zero_le.trans (Nat.not_lt.mp hik)),
          YoungDiagram.rowLen_eq_zero_of_colLen_le (μ.colLen_zero_le.trans (by omega)),
          Nat.zero_sub]
    · rintro rfl
      refine ⟨?_, fun i hik ↦ ⟨by rw [rowLen_stripFirstRowCol], ?_⟩⟩
      · rw [YoungDiagram.card_eq_sum_range_rowLen (stripFirstRowCol μ.1)
          ((colLen_zero_stripFirstRowCol_le μ.1).trans μ.colLen_zero_le), hsum_μ]
        simp_rw [rowLen_stripFirstRowCol]; rw [hsum_k]; omega
      · rw [rowLen_stripFirstRowCol]
        have := μ.1.rowLen_anti i (i + 1) (Nat.le_succ i); omega
  · ext ν; simp only [mem_rimRemoveShapes_iff, Finset.notMem_empty, iff_false, not_and]
    intro hcard hrows
    have hk : 0 < k := hk1
    have hrange_k : Finset.range k = Finset.range ((k - 1) + 1) :=
      congrArg Finset.range (by omega)
    have hsum_ν : ν.1.card = ∑ i ∈ Finset.range k, ν.1.rowLen i :=
      YoungDiagram.card_eq_sum_range_rowLen ν.1 ν.colLen_zero_le
    have hlow : ∑ i ∈ Finset.range (k - 1), (μ.1.rowLen (i + 1) - 1) ≤ ν.1.card := by
      rw [hsum_ν, hrange_k, Finset.sum_range_succ]
      exact (Finset.sum_le_sum fun i hi ↦
        (hrows i (by have := Finset.mem_range.mp hi; omega)).1).trans (Nat.le_add_right _ _)
    have hμ_split : μ.1.card =
        μ.1.rowLen 0 + ∑ i ∈ Finset.range (k - 1), μ.1.rowLen (i + 1) := by
      rw [YoungDiagram.card_eq_sum_range_rowLen μ.1 μ.colLen_zero_le,
        ← Finset.sum_range_add_sum_Ico _ hk, Finset.sum_range_one, Finset.sum_Ico_eq_sum_range]
      simp [Nat.add_comm]
    have h1 : k - 1 = ∑ _ ∈ Finset.range (k - 1), 1 := by simp
    have hsub_sum : ∑ i ∈ Finset.range (k - 1), μ.1.rowLen (i + 1) ≤
        (∑ i ∈ Finset.range (k - 1), (μ.1.rowLen (i + 1) - 1)) + (k - 1) := by
      calc ∑ i ∈ Finset.range (k - 1), μ.1.rowLen (i + 1)
          ≤ ∑ i ∈ Finset.range (k - 1), ((μ.1.rowLen (i + 1) - 1) + 1) :=
            Finset.sum_le_sum fun i _ ↦ by omega
        _ = (∑ i ∈ Finset.range (k - 1), (μ.1.rowLen (i + 1) - 1)) + (k - 1) := by
            rw [Finset.sum_add_distrib, ← h1]
    by_cases hrow0 : μ.1.rowLen 0 < m
    · omega
    · have hrow0_eq : μ.1.rowLen 0 = m := le_antisymm (μ.rowLen_le 0) (not_lt.mp hrow0)
      have hk2 : 2 ≤ k ∧ μ.1.rowLen (k - 1) = 0 := by omega
      have hsub_strict : ∑ i ∈ Finset.range (k - 1), μ.1.rowLen (i + 1) <
          (∑ i ∈ Finset.range (k - 1), (μ.1.rowLen (i + 1) - 1)) + (k - 1) := by
        calc ∑ i ∈ Finset.range (k - 1), μ.1.rowLen (i + 1)
            < ∑ i ∈ Finset.range (k - 1), ((μ.1.rowLen (i + 1) - 1) + 1) := by
              refine Finset.sum_lt_sum (fun i _ ↦ by omega)
                ⟨k - 2, Finset.mem_range.mpr (by omega), ?_⟩
              rw [show k - 2 + 1 = k - 1 by omega, hk2.2]; omega
          _ = (∑ i ∈ Finset.range (k - 1), (μ.1.rowLen (i + 1) - 1)) + (k - 1) := by
              rw [Finset.sum_add_distrib, ← h1]
      omega

/-- **Cohomological Pieri-Bethe determinant identity** (`Subsection 3.5`, lines 730–739):
for $1 \le k \le n$, when `CohBetheEq k n x u z` holds, the alternant determinants satisfy the
eigenvalue relation for $M^C(z)^T$ with eigenvalue $\sum_{j : \mathrm{Fin}\,k} x_j$. -/
theorem cohAlternantMat_det_pieri_bethe {R : Type*} [CommRing R] {k n : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ n) (x : Fin k → R) (u : ℕ → R) (z : R) (hbethe : CohBetheEq k n x u z)
    (μ : YoungDiagram.BoxDiagram k (n - k)) :
    (∑ lam ∈ addBoxShapes k (n - k) μ, (cohAlternantMat k x u lam.1).det) +
      (∑ i : Fin k, u (subsetEmb hk μ i : ℕ)) * (cohAlternantMat k x u μ.1).det +
      z * (∑ ν ∈ rimRemoveShapes k (n - k) μ, (cohAlternantMat k x u ν.1).det) =
    (∑ j : Fin k, x j) * (cohAlternantMat k x u μ.1).det := by
  classical
  let b : Fin k → ℕ := fun i ↦ μ.1.rowLen i.val + k - 1 - i.val
  have hu_sum : (∑ i : Fin k, u (subsetEmb hk μ i : ℕ)) = ∑ m : Fin k, u (b m) := by
    rw [← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    have hidx : k - 1 - (k - (i.val + 1)) = i.val := by omega
    simp only [coe_subsetEmb_apply, Fin.revPerm_apply, Fin.val_rev, hidx, b]
    congr 1; omega
  have hcol_sum := det_updateCol_sub_sum k (cohAlternantMat k x u μ.1) x (fun m ↦ u (b m))
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := ValidAddIdx μ) (f := fun m : Fin k ↦
      ((cohAlternantMat k x u μ.1).updateCol m
        (fun p ↦ (x p - u (b m)) * cohAlternantMat k x u μ.1 p m)).det)
  have hvalid_sum :
      (∑ m ∈ Finset.univ.filter (ValidAddIdx μ),
        ((cohAlternantMat k x u μ.1).updateCol m
          (fun p ↦ (x p - u (b m)) * cohAlternantMat k x u μ.1 p m)).det) =
      ∑ lam ∈ addBoxShapes k (n - k) μ, (cohAlternantMat k x u lam.1).det := by
    refine Finset.sum_bij
      (fun m hm ↦ (addBoxShapes_equiv_validIdx μ ⟨m, (Finset.mem_filter.mp hm).2⟩).1)
      (fun m hm ↦ (addBoxShapes_equiv_validIdx μ ⟨m, (Finset.mem_filter.mp hm).2⟩).2)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by
        have h' := (addBoxShapes_equiv_validIdx μ).injective (Subtype.ext h)
        exact congrArg Subtype.val h')
      (fun lam hlam ↦ ⟨((addBoxShapes_equiv_validIdx μ).symm ⟨lam, hlam⟩).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((addBoxShapes_equiv_validIdx μ).symm ⟨lam, hlam⟩).2⟩,
        congrArg Subtype.val ((addBoxShapes_equiv_validIdx μ).apply_symm_apply ⟨lam, hlam⟩)⟩)
      (fun m hm ↦ ?_)
    congr 1; ext p i
    dsimp only [addBoxShapes_equiv_validIdx, Equiv.coe_fn_mk]
    by_cases him : i = m
    · subst him; simp only [Matrix.updateCol_self, factAlternantMat_apply, b,
        rowLen_incRowDiagram, i.isLt, ↓reduceDIte, ↓reduceIte]
      rw [show μ.1.rowLen i.val + 1 + k - 1 - i.val =
        (μ.1.rowLen i.val + k - 1 - i.val) + 1 by omega, cohFallingFact_succ]; ring
    · simp only [Matrix.updateCol_ne him, factAlternantMat_apply,
        rowLen_incRowDiagram, i.isLt, ↓reduceDIte,
        ite_eq_right_iff.mpr (fun h ↦ absurd h him)]
  have hnot_eq : ∀ m ∈ Finset.univ.filter (fun m : Fin k ↦ ¬ ValidAddIdx μ m),
      m.val ≠ 0 → ((cohAlternantMat k x u μ.1).updateCol m
        (fun p ↦ (x p - u (b m)) * cohAlternantMat k x u μ.1 p m)).det = 0 := by
    intro m hm hm0
    have hnp := (Finset.mem_filter.mp hm).2
    have hle0 := μ.rowLen_le 0
    have hanti0 := μ.1.rowLen_anti 0 m.val (Nat.zero_le m.val)
    have hanti_step := μ.1.rowLen_anti (m.val - 1) m.val (by omega)
    have hanti_prev := μ.1.rowLen_anti 0 (m.val - 1) (Nat.zero_le _)
    have heq_row : μ.1.rowLen m.val = μ.1.rowLen (m.val - 1) := by
      by_cases hlt_m : μ.1.rowLen m.val < n - k
      · by_contra hne
        exact hnp ⟨hlt_m, fun _ ↦ by omega⟩
      · omega
    let m' : Fin k := ⟨m.val - 1, by omega⟩
    have hm_ne : m ≠ m' := Fin.ne_of_val_ne (by simp [m']; omega)
    refine Matrix.det_zero_of_column_eq hm_ne fun p ↦ ?_
    simp only [Matrix.updateCol_ne hm_ne.symm, Matrix.updateCol_self, factAlternantMat_apply,
      b, m', heq_row,
      show μ.1.rowLen (m.val - 1) + k - 1 - (m.val - 1) =
        (μ.1.rowLen (m.val - 1) + k - 1 - m.val) + 1 by omega, cohFallingFact_succ]; ring
  have hrest_sum :
      (∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ ¬ ValidAddIdx μ m),
        ((cohAlternantMat k x u μ.1).updateCol m
          (fun p ↦ (x p - u (b m)) * cohAlternantMat k x u μ.1 p m)).det) =
      z * ∑ ν ∈ rimRemoveShapes k (n - k) μ, (cohAlternantMat k x u ν.1).det := by
    by_cases hfull : μ.1.rowLen 0 = n - k ∧ (k = 1 ∨ 1 ≤ μ.1.rowLen (k - 1))
    · obtain ⟨hrow0, hlast⟩ := hfull
      rw [(rimRemoveShapes_cases hk1 μ).1 ⟨hrow0, hlast⟩, Finset.sum_singleton]
      let m0 : Fin k := ⟨0, hk1⟩
      have hm0_in : m0 ∈ Finset.univ.filter (fun m : Fin k ↦ ¬ ValidAddIdx μ m) := by
        simp [ValidAddIdx, m0, hrow0]
      rw [← Finset.add_sum_erase _ _ hm0_in, Finset.sum_eq_zero (fun m hm ↦ hnot_eq m
        (Finset.mem_of_mem_erase hm) (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hm))), add_zero]
      let M0 := (cohAlternantMat k x u μ.1).updateCol m0
        (fun p ↦ (x p - u (b m0)) * cohAlternantMat k x u μ.1 p m0)
      have hM0_col0 : ∀ p : Fin k, M0 p m0 = (-1 : R) ^ (k - 1) * z := fun p ↦ by
        simp only [M0, Matrix.updateCol_self, factAlternantMat_apply, b, m0, hrow0]
        rw [mul_comm, ← cohFallingFact_succ, show n - k + k - 1 - 0 + 1 = n by omega]
        exact (cohBetheEq_iff k n x u z).mp hbethe p
      let μ' : YoungDiagram.BoxDiagram k (n - k) :=
        ⟨stripFirstRowCol μ.1, fitsInBox_stripFirstRowCol μ.2⟩
      have hperm : M0.submatrix id (finRotate k) =
          (cohAlternantMat k x u μ'.1).updateCol ⟨k - 1, by omega⟩
            (fun _ ↦ (-1 : R) ^ (k - 1) * z) := by
        ext p i; simp only [Matrix.submatrix_apply, id_eq]
        by_cases hik : i.val + 1 < k
        · have hi_ne : i ≠ ⟨k - 1, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
          have hrot : finRotate k i = ⟨i.val + 1, hik⟩ := Fin.ext (by
            simp [finRotate_apply, Fin.val_add, Nat.mod_eq_of_lt hik])
          have hrot_ne : finRotate k i ≠ m0 := Fin.ne_of_val_ne (by rw [hrot]; simp [m0])
          rw [Matrix.updateCol_ne hi_ne]
          change M0 p (finRotate k i) = cohAlternantMat k x u μ'.1 p i
          dsimp only [M0]
          rw [Matrix.updateCol_ne hrot_ne, hrot]
          simp only [factAlternantMat_apply, μ', rowLen_stripFirstRowCol]
          rcases hlast with rfl | h1
          · omega
          · have hge1 : 1 ≤ μ.1.rowLen (i.val + 1) :=
              (μ.1.rowLen_anti (i.val + 1) (k - 1) (by omega)).trans' h1
            congr 1; omega
        · have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hrot : finRotate k ⟨k - 1, by omega⟩ = m0 := Fin.ext (by
            simp [finRotate_apply, Fin.val_add, m0, show k - 1 + 1 = k by omega])
          rw [hi_eq, Matrix.updateCol_self, hrot, hM0_col0]
      have hdet_rot := Matrix.det_permute' (finRotate k) M0
      rw [hperm, sign_finRotate_eq] at hdet_rot
      have hcol_last : ∀ p : Fin k,
          (cohAlternantMat k x u μ'.1) p ⟨k - 1, by omega⟩ = 1 := fun p ↦ by
        simp only [factAlternantMat_apply, μ', rowLen_stripFirstRowCol]
        rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (μ.colLen_zero_le.trans (by omega)),
          Nat.zero_sub, show 0 + k - 1 - (k - 1) = 0 by omega, cohFallingFact_zero]
      have heq_smul : (cohAlternantMat k x u μ'.1).updateCol ⟨k - 1, by omega⟩
          (fun _ ↦ (-1 : R) ^ (k - 1) * z) =
          (cohAlternantMat k x u μ'.1).updateCol ⟨k - 1, by omega⟩
            (((-1 : R) ^ (k - 1) * z) •
              fun p ↦ (cohAlternantMat k x u μ'.1) p ⟨k - 1, by omega⟩) := by
        congr 1; ext p; simp only [Pi.smul_apply, smul_eq_mul, hcol_last p, mul_one]
      have hupd_self : (cohAlternantMat k x u μ'.1).updateCol ⟨k - 1, by omega⟩
          (fun p ↦ (cohAlternantMat k x u μ'.1) p ⟨k - 1, by omega⟩) =
          cohAlternantMat k x u μ'.1 := by
        ext p j; by_cases hj : j = ⟨k - 1, by omega⟩ <;> simp [hj]
      rw [heq_smul, Matrix.det_updateCol_smul, hupd_self, Units.val_pow_eq_pow_val,
        Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one] at hdet_rot
      have hmul_sign := congrArg (fun t : R ↦ (-1 : R) ^ (k - 1) * t) hdet_rot
      have hsign_sq : (-1 : R) ^ (k - 1) * ((-1 : R) ^ (k - 1) * z) = z := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      have hsign_M0 : (-1 : R) ^ (k - 1) * ((-1 : R) ^ (k - 1) * M0.det) = M0.det := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [← mul_assoc ((-1 : R) ^ (k - 1)), hsign_sq, hsign_M0] at hmul_sign
      exact hmul_sign.symm
    · rw [(rimRemoveShapes_cases hk1 μ).2 hfull, Finset.sum_empty, mul_zero]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      by_cases hm0 : m.val = 0
      · have hnp := (Finset.mem_filter.mp hm).2
        have hrow0 : μ.1.rowLen 0 = n - k := by
          simp only [ValidAddIdx, hm0, not_and, not_forall, not_lt] at hnp
          have hle := μ.rowLen_le 0; by_contra hne; obtain ⟨hpos, _⟩ := hnp (by omega); omega
        have hk2 : 2 ≤ k ∧ μ.1.rowLen (k - 1) = 0 := by
          by_cases hk_eq : k = 1
          · exact absurd ⟨hrow0, Or.inl hk_eq⟩ hfull
          · refine ⟨by omega, ?_⟩; by_contra hlast0
            exact hfull ⟨hrow0, Or.inr (by omega)⟩
        let mlast : Fin k := ⟨k - 1, by omega⟩
        have hm_ne : m ≠ mlast := Fin.ne_of_val_ne (by simp [mlast, hm0]; omega)
        let M0 := (cohAlternantMat k x u μ.1).updateCol m
          (fun p ↦ (x p - u (b m)) * cohAlternantMat k x u μ.1 p m)
        have hupd_smul : M0 = M0.updateCol m
            (((-1 : R) ^ (k - 1) * z) • fun p ↦ M0 p mlast) := by
          ext p j; by_cases hj : j = m
          · subst hj; simp only [M0, Matrix.updateCol_self, Matrix.updateCol_ne hm_ne.symm,
              factAlternantMat_apply, b, hm0, hrow0, mlast, Pi.smul_apply, smul_eq_mul]
            rw [hk2.2, show 0 + k - 1 - (k - 1) = 0 by omega, cohFallingFact_zero, mul_one,
              mul_comm, ← cohFallingFact_succ, show n - k + k - 1 - 0 + 1 = n by omega]
            exact (cohBetheEq_iff k n x u z).mp hbethe p
          · simp [Matrix.updateCol_ne hj]
        change M0.det = 0
        rw [hupd_smul, Matrix.det_updateCol_smul,
          Matrix.det_zero_of_column_eq hm_ne (fun p ↦ by simp [Matrix.updateCol_self,
            Matrix.updateCol_ne hm_ne.symm]), mul_zero]
      · exact hnot_eq m hm hm0
  rw [← hsplit, hvalid_sum, hrest_sum] at hcol_sum
  rw [hu_sum]; linear_combination hcol_sum

/-- **Cohomological Pieri-Bethe identity** (`Subsection 3.5`, lines 730–739): for $1 \le k \le n$,
when `x` is injective and satisfies `CohBetheEq k n x u z`, `factSchurDet` satisfies the
eigenvalue equation for $M^C(z)^T$ with eigenvalue $\sum_{j : \mathrm{Fin}\,k} x_j$. -/
theorem factSchurDet_pieri_bethe {K : Type*} [Field K] {k n : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    {x : Fin k → K} (hx : Function.Injective x) (u : ℕ → K) (z : K)
    (hbethe : CohBetheEq k n x u z) (μ : YoungDiagram.BoxDiagram k (n - k)) :
    (∑ lam ∈ addBoxShapes k (n - k) μ, factSchurDet k lam.1 x u) +
      (∑ i : Fin k, u (subsetEmb hk μ i : ℕ)) * factSchurDet k μ.1 x u +
      z * (∑ ν ∈ rimRemoveShapes k (n - k) μ, factSchurDet k ν.1 x u) =
    (∑ j : Fin k, x j) * factSchurDet k μ.1 x u := by
  have hvan : vandermondeDesc k x ≠ 0 := vandermondeDesc_ne_zero_of_injective hx
  have hdet := cohAlternantMat_det_pieri_bethe hk1 hk x u z hbethe μ
  simp only [factSchurDet, div_eq_mul_inv, ← Finset.sum_mul]
  linear_combination (vandermondeDesc k x)⁻¹ * hdet

/-- **Cohomological Pieri-Bethe identity** (`Subsection 3.5`, lines 730–739) for
`evalFactSchur`: when `x` is injective and satisfies `CohBetheEq k n x u z`, `evalFactSchur`
satisfies the eigenvalue equation for $M^C(z)^T$ with eigenvalue
$\sum_{j : \mathrm{Fin}\,k} x_j$. -/
theorem evalFactSchur_pieri_bethe {K : Type*} [Field K] {k n : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    {x : Fin k → K} (hx : Function.Injective x) (u : ℕ → K) (z : K)
    (hbethe : CohBetheEq k n x u z) (μ : YoungDiagram.BoxDiagram k (n - k)) :
    (∑ lam ∈ addBoxShapes k (n - k) μ, evalFactSchur k lam.1 x u) +
      (∑ i : Fin k, u (subsetEmb hk μ i : ℕ)) * evalFactSchur k μ.1 x u +
      z * (∑ ν ∈ rimRemoveShapes k (n - k) μ, evalFactSchur k ν.1 x u) =
    (∑ j : Fin k, x j) * evalFactSchur k μ.1 x u := by
  simp_rw [← factSchurDet_eq_evalFactSchur k _ hx u]
  exact factSchurDet_pieri_bethe hk1 hk hx u z hbethe μ

/-- **On-shell cohomological Bethe eigenvector theorem** (`Subsection 3.5`, lines 730–739):
for $1 \le k \le n$ and injective $\mathbf{x}$ solving `CohBetheEq k n x u z`,
`cohOffShellBetheVector k n x u` is an eigenvector of `(cohQuantumMultMat k n hk u z)ᵀ` with
eigenvalue $\sum_{j : \mathrm{Fin}\,k} x_j$. -/
theorem cohQuantumMultMat_transpose_mulVec_betheVector {K : Type*} [Field K] {k n : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ n) {x : Fin k → K} (hx : Function.Injective x) (u : ℕ → K) (z : K)
    (hbethe : CohBetheEq k n x u z) :
    (cohQuantumMultMat k n hk u z)ᵀ.mulVec (cohOffShellBetheVector k n x u) =
      (∑ j : Fin k, x j) • cohOffShellBetheVector k n x u := by
  ext μ
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, cohQuantumMultMat, Matrix.of_apply,
    cohOffShellBetheVector, Pi.smul_apply, smul_eq_mul, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_singleton, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
  exact evalFactSchur_pieri_bethe hk1 hk hx u z hbethe μ

private lemma sum_basisVec_apply {R : Type*} [CommRing R] {k m : ℕ}
    (S : Finset (YoungDiagram.BoxDiagram k m)) (lam : YoungDiagram.BoxDiagram k m) :
    (∑ a ∈ S, basisVec (R := R) a lam) = if lam ∈ S then 1 else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single lam (fun a _ ha ↦ basisVec_of_ne ha.symm) (fun h' ↦ absurd h h'),
      basisVec_self]
  · exact Finset.sum_eq_zero fun a ha ↦ basisVec_of_ne (fun heq ↦ h (heq ▸ ha))

/-- The `(lam, μ)` matrix entry of `mcOperator` in the Schubert basis `basisVec` equals
`cohQuantumMultMat k n hk u z lam μ`. -/
theorem mcOperator_basisVec_apply {R : Type*} [CommRing R] (k n : ℕ) (hk : k ≤ n) (u : ℕ → R)
    (z : R) (μ lam : YoungDiagram.BoxDiagram k (n - k)) :
    mcOperator k n hk u z (basisVec μ) lam = cohQuantumMultMat k n hk u z lam μ := by
  rw [mcOperator_basisVec]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, sum_basisVec_apply,
    cohQuantumMultMat, Matrix.of_apply]
  by_cases h : lam = μ <;> simp [h]

/-- **On-shell cohomological Bethe eigenvector theorem for `mcOperator`**
(`Subsection 3.5`, lines 730–739): for $1 \le k \le n$ and injective $\mathbf{x}$ solving
`CohBetheEq k n x u z`, `cohOffShellBetheVector k n x u` is an eigenvector of the transpose of
`mcOperator k n hk u z` with eigenvalue $\sum_{j : \mathrm{Fin}\,k} x_j$. -/
theorem mcOperator_transpose_betheVector {K : Type*} [Field K] {k n : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ n) {x : Fin k → K} (hx : Function.Injective x) (u : ℕ → K) (z : K)
    (hbethe : CohBetheEq k n x u z) (μ : YoungDiagram.BoxDiagram k (n - k)) :
    ∑ lam : YoungDiagram.BoxDiagram k (n - k),
      mcOperator k n hk u z (basisVec μ) lam * cohOffShellBetheVector k n x u lam =
    (∑ j : Fin k, x j) * cohOffShellBetheVector k n x u μ := by
  have h := congrFun (cohQuantumMultMat_transpose_mulVec_betheVector hk1 hk hx u z hbethe) μ
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul] at h
  simpa only [mcOperator_basisVec_apply] using h

end Papers.arxiv_2510_21653
