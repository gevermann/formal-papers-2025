module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puja Sonawane, A. Sathish Kumar, "On
   Hermite type sampling Kantorovich operators in the settings of mixed norm Spaces",
   arXiv:2506.02468, https://arxiv.org/abs/2506.02468. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02468.OperatorRegularity
public import Papers.arxiv_2506_02468.DirectApproximation
public import Papers.arxiv_2506_02468.DirectTheorems

/-!
# Simultaneous Approximation Theorems for Hermite-Type Sampling Kantorovich Operators

Simultaneous uniform convergence (`thm4`), quantitative anisotropic modulus-of-continuity error
estimates in extended-real (`thm5`) and real (`thm5_real`) form, and the simultaneous
Voronovskaja asymptotic formula (`thm6`) for mixed partial derivatives of `kantorovichHermiteOp`.

## Main declarations

* `thm4`: Simultaneous uniform convergence in `supNorm` for mixed partial derivatives up to
  order `n`.
* `thm5`, `thm5_real`: Extended-real (`ℝ≥0∞`) and real-valued simultaneous quantitative rates in
  terms of `modulusOfContinuity` and discrete absolute moments.
* `thm6`: Simultaneous Voronovskaja-type asymptotic formula for `C_b^{n+1}` functions and
  kernels with constant discrete algebraic moments up to order `n + 1`.

## Source correspondence

Corresponds to `main.tex` (Section 3, Theorems 4, 5, and 6).

## Formalization Notes

`thm5` states the Theorem 5 (`main.tex`, lines 583–597) quantitative estimate in `ℝ≥0∞` via
`eAbsMoment` under the exact stated hypotheses, while `thm5_real` gives the `ℝ`-valued bound via
`absMoment` under the explicit finiteness hypotheses `eAbsMoment (iteratedDeriv a φ) (n + 1) < ∞`
and `eAbsMoment (iteratedDeriv b (ψ i)) (n + 1) < ∞` (which are not implied by `M_n(φ^{(a)}) < ∞`
and `M_{n+1}(φ) < ∞`). See `README.md ## Formalization Notes`.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_02468

private abbrev multiBox (d m : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.range (m + 1))

private abbrev multiBoxVec {d : ℕ} (q : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun i : Fin d ↦ Finset.range (q i + 1))

private abbrev mom4 (χ : ℝ → ℝ) (r : ℕ) : ℝ :=
  absMoment χ (r + 1) + 2 * absMoment χ r + absMoment χ 1 + 2 * absMoment χ 0

private abbrev eMom4 (χ : ℝ → ℝ) (r : ℕ) : ℝ≥0∞ :=
  eAbsMoment χ (r + 1) + 2 * eAbsMoment χ r + eAbsMoment χ 1 + 2 * eAbsMoment χ 0

private lemma mem_multiBoxVec_le {d : ℕ} {q b : Fin d → ℕ} (hb : b ∈ multiBoxVec q) :
    b ≤ q :=
  fun i ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hb i))

private lemma hasMomentSeries_iteratedDeriv_of_le {M D a r : ℕ} {g : ℝ → ℝ}
    (hg_mom : HasMomentSeries g M)
    (hg_dmom : ∀ l, 1 ≤ l → l ≤ D → HasMomentSeries (iteratedDeriv l g) M)
    (ha : a ≤ D) (hr : r ≤ M) : HasMomentSeries (iteratedDeriv a g) r := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · simpa only [iteratedDeriv_zero] using hg_mom.mono hr
  · exact (hg_dmom a ha0 ha).mono hr

private lemma mom4_nonneg (χ : ℝ → ℝ) (r : ℕ) : 0 ≤ mom4 χ r := by
  have h0 := absMoment_nonneg χ 0
  have h1 := absMoment_nonneg χ 1
  have hr := absMoment_nonneg χ r
  have hr1 := absMoment_nonneg χ (r + 1)
  positivity

private lemma ofReal_mom4 {χ : ℝ → ℝ} {r n : ℕ} (hr : r ≤ n)
    (hfin : eAbsMoment χ (n + 1) < ∞) (hbdd : BddAbove (Set.range fun x ↦ |χ x|)) :
    ENNReal.ofReal (mom4 χ r) = eMom4 χ r := by
  have hof (a : ℕ) (ha : a ≤ n + 1) : ENNReal.ofReal (absMoment χ a) = eAbsMoment χ a := by
    rw [absMoment_def, ENNReal.ofReal_toReal (eAbsMoment_lt_top_of_le ha hfin hbdd).ne]
  have h1 : 0 ≤ absMoment χ (r + 1) := absMoment_nonneg _ _
  have h2 : 0 ≤ 2 * absMoment χ r := mul_nonneg zero_le_two (absMoment_nonneg _ _)
  have h3 : 0 ≤ absMoment χ 1 := absMoment_nonneg _ _
  have h4 : 0 ≤ 2 * absMoment χ 0 := mul_nonneg zero_le_two (absMoment_nonneg _ _)
  dsimp only [mom4, eMom4]
  rw [ENNReal.ofReal_add (add_nonneg (add_nonneg h1 h2) h3) h4,
    ENNReal.ofReal_add (add_nonneg h1 h2) h3, ENNReal.ofReal_add h1 h2,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    hof (r + 1) (by omega), hof r (by omega), hof 1 (by omega), hof 0 (by omega)]

private lemma mixedPartial_add_sub {d n l a p : ℕ} {j b q : Fin d → ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f)
    (hap : a ≤ p) (hbq : b ≤ q) (hord : l + (p - a) + multiAbs (j + (q - b)) ≤ n) :
    mixedPartial l j (mixedPartial (p - a) (q - b) f) =
      mixedPartial (l + p - a) (j + q - b) f := by
  have hpa : l + (p - a) = l + p - a := by omega
  have hqb : j + (q - b) = j + q - b := funext fun i ↦ (Nat.add_sub_assoc (hbq i) (j i)).symm
  rw [← hpa, ← hqb, ← mixedPartial_add hf (by exact_mod_cast hord)]

private lemma mixedPartial_kantorovichHermiteOp_sub_eq {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ n φ) (hφ_bdd : ∀ q ≤ n, IsContinuousBounded (iteratedDeriv q φ))
    (hψ_cd : ∀ i : Fin d, ContDiff ℝ n (ψ i))
    (hψ_bdd : ∀ i : Fin d, ∀ q ≤ n, IsContinuousBounded (iteratedDeriv q (ψ i)))
    (hφ_ker : IsKernelOfOrder φ n) (hψ_ker : ∀ i : Fin d, IsKernelOfOrder (ψ i) n)
    (hφ_mom : ∀ l, 1 ≤ l → l ≤ n → HasMomentSeries (iteratedDeriv l φ) n)
    (hψ_mom : ∀ i : Fin d, ∀ l, 1 ≤ l → l ≤ n → HasMomentSeries (iteratedDeriv l (ψ i)) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f)
    {p : ℕ} {q : Fin d → ℕ} (hpq : p + multiAbs q ≤ n)
    (pt : ℝ × EuclideanSpace ℝ (Fin d)) :
    mixedPartial p q (kantorovichHermiteOp d n w φ ψ f) pt - mixedPartial p q f pt =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ multiBoxVec q,
        (p.choose a : ℝ) * (multiChoose q b : ℝ) * w ^ (a + multiAbs b) *
          centeredError d (n - (p + multiAbs q - a - multiAbs b)) w
            (iteratedDeriv a φ) (fun i ↦ iteratedDeriv (b i) (ψ i))
            (mixedPartial (p - a) (q - b) f) pt := by
  let T (a : ℕ) (b : Fin d → ℕ) : ℝ :=
    (p.choose a : ℝ) * (multiChoose q b : ℝ) * w ^ (a + multiAbs b) *
      kantorovichHermiteOp d (n - (p + multiAbs q - a - multiAbs b)) w
        (iteratedDeriv a φ) (fun i ↦ iteratedDeriv (b i) (ψ i))
        (mixedPartial (p - a) (q - b) f) pt
  let E (a : ℕ) (b : Fin d → ℕ) : ℝ :=
    (p.choose a : ℝ) * (multiChoose q b : ℝ) * w ^ (a + multiAbs b) *
      centeredError d (n - (p + multiAbs q - a - multiAbs b)) w
        (iteratedDeriv a φ) (fun i ↦ iteratedDeriv (b i) (ψ i))
        (mixedPartial (p - a) (q - b) f) pt
  have hdiff (a : ℕ) (ha : a ∈ Finset.range (p + 1)) (b : Fin d → ℕ) (hb : b ∈ multiBoxVec q) :
      T a b - E a b = if a = 0 ∧ b = 0 then mixedPartial p q f pt else 0 := by
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      have hce := centeredError_eq_kantorovichHermiteOp_sub hw
        (hφ_ker.mono (Nat.sub_le n (p + multiAbs q)))
        (fun i ↦ (hψ_ker i).mono (Nat.sub_le n (p + multiAbs q)))
        (hf.mixedPartial hpq) pt
      have hq0 : q - 0 = q := funext fun i ↦ Nat.sub_zero (q i)
      dsimp only [T, E]
      simp only [Nat.choose_zero_right, Nat.cast_one, multiChoose_zero_right, mul_one,
        multiAbs_zero, add_zero, pow_zero, one_mul, Nat.sub_zero, Pi.zero_apply,
        iteratedDeriv_zero, and_self, ↓reduceIte]
      rw [hq0, hce, sub_sub_cancel]
    · have ha_le : a ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have hb_le : b ≤ q := mem_multiBoxVec_le hb
      have hbm : multiAbs b ≤ multiAbs q := Finset.sum_le_sum fun i _ ↦ hb_le i
      have hord : (p - a) + multiAbs (q - b) ≤ n := by rw [multiAbs_sub hb_le]; omega
      have hf_mp := hf.mixedPartial hord
      rw [show n - ((p - a) + multiAbs (q - b)) = n - (p + multiAbs q - a - multiAbs b) by
        rw [multiAbs_sub hb_le]; omega] at hf_mp
      have hg_mom :=
        hasMomentSeries_iteratedDeriv_of_le (r := n - (p + multiAbs q - a - multiAbs b))
          hφ_ker.2.2 hφ_mom (by omega : a ≤ n) (Nat.sub_le n _)
      have hh_mom (i : Fin d) :=
        hasMomentSeries_iteratedDeriv_of_le (r := n - (p + multiAbs q - a - multiAbs b))
          (hψ_ker i).2.2 (hψ_mom i) ((le_multiAbs b i).trans (by omega)) (Nat.sub_le n _)
      have hzero : (∑' k : ℤ, iteratedDeriv a φ (w * pt.1 - k)) = 0 ∨
          ∃ i : Fin d, (∑' m : ℤ, iteratedDeriv (b i) (ψ i) (w * pt.2 i - m)) = 0 := by
        by_cases ha0 : a = 0
        · have hb0 : b ≠ 0 := fun h ↦ hab ⟨ha0, h⟩
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hb0
          refine Or.inr ⟨i₀, (hψ_ker i₀).tsum_iteratedDeriv_eq_zero (hψ_cd i₀)
            (fun l hl1 hln ↦ (hψ_mom i₀ l hl1 hln).mono (Nat.zero_le n))
            (Nat.pos_of_ne_zero hi₀) ((le_multiAbs b i₀).trans (by omega)) (w * pt.2 i₀)⟩
        · refine Or.inl (hφ_ker.tsum_iteratedDeriv_eq_zero hφ_cd
            (fun l hl1 hln ↦ (hφ_mom l hl1 hln).mono (Nat.zero_le n))
            (Nat.pos_of_ne_zero ha0) (by omega) (w * pt.1))
      have hce := centeredError_eq_kantorovichHermiteOp hw hg_mom hh_mom hf_mp pt hzero
      simp only [T, E, hab, ↓reduceIte, hce, sub_self]
  have hsum_diff : (∑ a ∈ Finset.range (p + 1), ∑ b ∈ multiBoxVec q, T a b) -
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ multiBoxVec q, E a b = mixedPartial p q f pt := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hdiff a ha b hb]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb0; simp [hb0]
      · exact fun h0 ↦ absurd (Fintype.mem_piFinset.2 fun i ↦
          Finset.mem_range.2 (Nat.succ_pos (q i))) h0
    · intro a _ ha0
      simp [ha0]
    · exact fun h0 ↦ absurd (Finset.mem_range.2 (Nat.succ_pos p)) h0
  rw [lemma1 hw hφ_cd hφ_bdd hψ_cd hψ_bdd hφ_ker hψ_ker hφ_mom hψ_mom hf hpq pt]
  change (∑ a ∈ Finset.range (p + 1), ∑ b ∈ multiBoxVec q, T a b) - mixedPartial p q f pt =
    ∑ a ∈ Finset.range (p + 1), ∑ b ∈ multiBoxVec q, E a b
  linarith [hsum_diff]

/-- Simultaneous uniform convergence of mixed partial derivatives `∂_x^p ∂_y^q (K_{n,w}^{φ,ψ} f)`
to `∂_x^p ∂_y^q f` on `IsMixedCu d n` for all `p + |q| ≤ n`. -/
theorem thm4 {d n : ℕ} {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ n φ)
    (hφ_bdd : ∀ q ≤ n, IsContinuousBounded (iteratedDeriv q φ))
    (hψ_cd : ∀ i : Fin d, ContDiff ℝ n (ψ i))
    (hψ_bdd : ∀ i : Fin d, ∀ q ≤ n, IsContinuousBounded (iteratedDeriv q (ψ i)))
    (hφ_ker : IsKernelOfOrder φ n) (hψ_ker : ∀ i : Fin d, IsKernelOfOrder (ψ i) n)
    (hφ_mom : ∀ l, 1 ≤ l → l ≤ n → HasMomentSeries (iteratedDeriv l φ) n)
    (hψ_mom : ∀ i : Fin d, ∀ l, 1 ≤ l → l ≤ n → HasMomentSeries (iteratedDeriv l (ψ i)) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f)
    {p : ℕ} {q : Fin d → ℕ} (hpq : p + multiAbs q ≤ n) :
    Tendsto (fun w ↦ supNorm (fun pt ↦
      mixedPartial p q (kantorovichHermiteOp d n w φ ψ f) pt - mixedPartial p q f pt))
      Filter.atTop (𝓝 0) := by
  let m' (a : ℕ) (b : Fin d → ℕ) : ℕ := n - (p + multiAbs q - a - multiAbs b)
  let G (a : ℕ) (b : Fin d → ℕ) (w : ℝ) : ℝ :=
    (p.choose a : ℝ) * (multiChoose q b : ℝ) * w ^ (m' a b) *
      supNorm (centeredError d (m' a b) w (iteratedDeriv a φ)
        (fun i ↦ iteratedDeriv (b i) (ψ i)) (mixedPartial (p - a) (q - b) f))
  have hG_tend (a : ℕ) (ha : a ∈ Finset.range (p + 1)) (b : Fin d → ℕ) (hb : b ∈ multiBoxVec q) :
      Tendsto (G a b) Filter.atTop (𝓝 0) := by
    have ha_le : a ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hb_le : b ≤ q := mem_multiBoxVec_le hb
    have hbm : multiAbs b ≤ multiAbs q := Finset.sum_le_sum fun i _ ↦ hb_le i
    have hord : (p - a) + multiAbs (q - b) ≤ n := by rw [multiAbs_sub hb_le]; omega
    have hf_mp : IsMixedCu d (m' a b) (mixedPartial (p - a) (q - b) f) := by
      simpa only [m', multiAbs_sub hb_le, show p - a + (multiAbs q - multiAbs b) =
        p + multiAbs q - a - multiAbs b by omega] using hf.mixedPartial hord
    have hg_mom := hasMomentSeries_iteratedDeriv_of_le (r := m' a b) hφ_ker.2.2 hφ_mom
      (by omega : a ≤ n) (Nat.sub_le n _)
    have hh_mom (i : Fin d) := hasMomentSeries_iteratedDeriv_of_le (r := m' a b) (hψ_ker i).2.2
      (hψ_mom i) ((le_multiAbs b i).trans (by omega)) (Nat.sub_le n _)
    have ht := (tendsto_supNorm_centeredError hg_mom hh_mom hf_mp).const_mul
      ((p.choose a : ℝ) * (multiChoose q b : ℝ))
    simpa only [G, mul_assoc, mul_zero] using ht
  have hsum_tend : Tendsto (fun w ↦ ∑ a ∈ Finset.range (p + 1), ∑ b ∈ multiBoxVec q, G a b w)
      Filter.atTop (𝓝 0) := by
    simpa using tendsto_finsetSum _ fun a ha ↦ tendsto_finsetSum _ fun b hb ↦ hG_tend a ha b hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ supNorm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with w hw1
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one hw1
  refine supNorm_le (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by
    dsimp only [G]; exact mul_nonneg (by positivity) (supNorm_nonneg _)) fun pt ↦ ?_
  rw [mixedPartial_kantorovichHermiteOp_sub_eq hw hφ_cd hφ_bdd hψ_cd hψ_bdd hφ_ker hψ_ker
    hφ_mom hψ_mom hf hpq pt]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_))
  have ha_le : a ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have hb_le : b ≤ q := mem_multiBoxVec_le hb
  have hbm : multiAbs b ≤ multiAbs q := Finset.sum_le_sum fun i _ ↦ hb_le i
  have hord : (p - a) + multiAbs (q - b) ≤ n := by rw [multiAbs_sub hb_le]; omega
  have hf_mp : IsMixedCu d (m' a b) (mixedPartial (p - a) (q - b) f) := by
    simpa only [m', multiAbs_sub hb_le, show p - a + (multiAbs q - multiAbs b) =
      p + multiAbs q - a - multiAbs b by omega] using hf.mixedPartial hord
  have hg_mom := hasMomentSeries_iteratedDeriv_of_le (r := m' a b) hφ_ker.2.2 hφ_mom
    (by omega : a ≤ n) (Nat.sub_le n _)
  have hh_mom (i : Fin d) := hasMomentSeries_iteratedDeriv_of_le (r := m' a b) (hψ_ker i).2.2
    (hψ_mom i) ((le_multiAbs b i).trans (by omega)) (Nat.sub_le n _)
  have habs_le := abs_le_supNorm (bddAbove_centeredError_of_isMixedCu hw hg_mom hh_mom hf_mp) pt
  have hpow_le : w ^ (a + multiAbs b) ≤ w ^ (m' a b) :=
    pow_le_pow_right₀ hw1 (by dsimp only [m']; omega)
  dsimp only [G]
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hw.le _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) habs_le
    (abs_nonneg _) (by positivity)

private lemma ennreal_supNorm_centeredError_le_of_fin {d m n : ℕ} {w : ℝ} (hw : 0 < w)
    (hm : m ≤ n) {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ}
    (hg : HasMomentSeries g n) (hh : ∀ i : Fin d, HasMomentSeries (h i) n)
    (hg1 : eAbsMoment g (n + 1) < ∞) (hh1 : ∀ i : Fin d, eAbsMoment (h i) (n + 1) < ∞)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d m f) :
    ENNReal.ofReal (supNorm (centeredError d m w g h f)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((m : ℤ) - (d + 1)) / w ^ m) *
        ∑ l ∈ Finset.range (m + 1), ∑ j ∈ multiBox d m,
          if l + multiAbs j = m then
            ENNReal.ofReal ((1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
              modulusOfContinuity (mixedPartial l j f) (1 / w) (fun _ ↦ 1 / w)) *
              eMom4 g l * ∏ i : Fin d, eMom4 (h i) (j i)
          else 0 := by
  have hg1' := eAbsMoment_lt_top_of_le (by omega : m + 1 ≤ n + 1) hg1 hg.2.2
  have hh1' (i : Fin d) := eAbsMoment_lt_top_of_le (by omega : m + 1 ≤ n + 1) (hh1 i) (hh i).2.2
  have hreal := supNorm_centeredError_le_modulusOfContinuity hw (hg.mono hm)
    (fun i ↦ (hh i).mono hm) hg1' hh1' hf
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  have hterm_nn (l : ℕ) (j : Fin d → ℕ) : 0 ≤ (if l + multiAbs j = m then
      (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
        modulusOfContinuity (mixedPartial l j f) (1 / w) (fun _ ↦ 1 / w) *
        mom4 g l * ∏ i : Fin d, mom4 (h i) (j i) else 0) := by
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (modulusOfContinuity_nonneg _ _ _)) (mom4_nonneg g l))
        (Finset.prod_nonneg fun i _ ↦ mom4_nonneg (h i) (j i))
    · exact le_rfl
  rw [ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hterm_nn _ _]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hterm_nn l _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hlj
  · have hm_g := ofReal_mom4 (by omega : l ≤ n) hg1 hg.2.2
    have hm_h : ENNReal.ofReal (∏ i : Fin d, mom4 (h i) (j i)) =
        ∏ i : Fin d, eMom4 (h i) (j i) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ mom4_nonneg (h i) (j i)]
      exact Finset.prod_congr rfl fun i _ ↦
        ofReal_mom4 ((le_multiAbs j i).trans (by omega)) (hh1 i) (hh i).2.2
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity)
        (modulusOfContinuity_nonneg _ _ _)) (mom4_nonneg g l)),
      ENNReal.ofReal_mul (mul_nonneg (by positivity) (modulusOfContinuity_nonneg _ _ _)),
      hm_g, hm_h]
  · exact ENNReal.ofReal_zero

/-- Extended-real simultaneous quantitative approximation rate in terms of `modulusOfContinuity`
and extended discrete absolute moments `eAbsMoment`. -/
theorem thm5 {d n : ℕ} {w : ℝ} (hw : 0 < w) {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ n φ)
    (hφ_bdd : ∀ q ≤ n, IsContinuousBounded (iteratedDeriv q φ))
    (hψ_cd : ∀ i : Fin d, ContDiff ℝ n (ψ i))
    (hψ_bdd : ∀ i : Fin d, ∀ q ≤ n, IsContinuousBounded (iteratedDeriv q (ψ i)))
    (hφ_ker : IsKernelOfOrder φ n) (hψ_ker : ∀ i : Fin d, IsKernelOfOrder (ψ i) n)
    (hφ_mom : ∀ l, 1 ≤ l → l ≤ n → HasMomentSeries (iteratedDeriv l φ) n)
    (hψ_mom : ∀ i : Fin d, ∀ l, 1 ≤ l → l ≤ n → HasMomentSeries (iteratedDeriv l (ψ i)) n)
    (hφ1 : eAbsMoment φ (n + 1) < ∞) (hψ1 : ∀ i : Fin d, eAbsMoment (ψ i) (n + 1) < ∞)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f)
    {p : ℕ} {q : Fin d → ℕ} (hpq : p + multiAbs q ≤ n) :
    ENNReal.ofReal (supNorm (fun pt ↦
      mixedPartial p q (kantorovichHermiteOp d n w φ ψ f) pt - mixedPartial p q f pt)) ≤
    ENNReal.ofReal (1 / w ^ (n - (p + multiAbs q))) *
      ∑ a ∈ Finset.range (p + 1),
        ∑ b ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (q i + 1)),
          ENNReal.ofReal ((p.choose a : ℝ) * (multiChoose q b : ℝ) *
            (2 : ℝ) ^ (((n - (p + multiAbs q - a - multiAbs b) : ℕ) : ℤ) - (d + 1))) *
            ∑ l ∈ Finset.range (n - (p + multiAbs q - a - multiAbs b) + 1),
              ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦
                  Finset.range (n - (p + multiAbs q - a - multiAbs b) + 1)),
                if l + multiAbs j = n - (p + multiAbs q - a - multiAbs b) then
                  ENNReal.ofReal ((1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                    modulusOfContinuity (mixedPartial (l + p - a) (j + q - b) f)
                      (1 / w) (fun _ ↦ 1 / w)) *
                    (eAbsMoment (iteratedDeriv a φ) (l + 1) +
                      2 * eAbsMoment (iteratedDeriv a φ) l +
                      eAbsMoment (iteratedDeriv a φ) 1 +
                      2 * eAbsMoment (iteratedDeriv a φ) 0) *
                    ∏ i : Fin d, (eAbsMoment (iteratedDeriv (b i) (ψ i)) (j i + 1) +
                      2 * eAbsMoment (iteratedDeriv (b i) (ψ i)) (j i) +
                      eAbsMoment (iteratedDeriv (b i) (ψ i)) 1 +
                      2 * eAbsMoment (iteratedDeriv (b i) (ψ i)) 0)
                else 0 := by
  let m' (a : ℕ) (b : Fin d → ℕ) : ℕ := n - (p + multiAbs q - a - multiAbs b)
  let S (a : ℕ) (b : Fin d → ℕ) : ℝ :=
    (p.choose a : ℝ) * (multiChoose q b : ℝ) * w ^ (a + multiAbs b) *
      supNorm (centeredError d (m' a b) w (iteratedDeriv a φ)
        (fun i ↦ iteratedDeriv (b i) (ψ i)) (mixedPartial (p - a) (q - b) f))
  have hS_nn (a : ℕ) (b : Fin d → ℕ) : 0 ≤ S a b := by
    dsimp only [S]; exact mul_nonneg (by positivity) (supNorm_nonneg _)
  have hsup_real : supNorm (fun pt ↦
      mixedPartial p q (kantorovichHermiteOp d n w φ ψ f) pt - mixedPartial p q f pt) ≤
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ multiBoxVec q, S a b := by
    refine supNorm_le (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hS_nn a b)
      fun pt ↦ ?_
    rw [mixedPartial_kantorovichHermiteOp_sub_eq hw hφ_cd hφ_bdd hψ_cd hψ_bdd hφ_ker hψ_ker
      hφ_mom hψ_mom hf hpq pt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_))
    have ha_le : a ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hb_le : b ≤ q := mem_multiBoxVec_le hb
    have hbm : multiAbs b ≤ multiAbs q := Finset.sum_le_sum fun i _ ↦ hb_le i
    have hord : (p - a) + multiAbs (q - b) ≤ n := by rw [multiAbs_sub hb_le]; omega
    have hf_mp : IsMixedCu d (m' a b) (mixedPartial (p - a) (q - b) f) := by
      simpa only [m', multiAbs_sub hb_le, show p - a + (multiAbs q - multiAbs b) =
        p + multiAbs q - a - multiAbs b by omega] using hf.mixedPartial hord
    have hg_mom := hasMomentSeries_iteratedDeriv_of_le (r := m' a b) hφ_ker.2.2 hφ_mom
      (by omega : a ≤ n) (Nat.sub_le n _)
    have hh_mom (i : Fin d) := hasMomentSeries_iteratedDeriv_of_le (r := m' a b) (hψ_ker i).2.2
      (hψ_mom i) ((le_multiAbs b i).trans (by omega)) (Nat.sub_le n _)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hw.le _)]
    exact mul_le_mul_of_nonneg_left
      (abs_le_supNorm (bddAbove_centeredError_of_isMixedCu hw hg_mom hh_mom hf_mp) pt)
      (by positivity)
  have hof : ENNReal.ofReal (supNorm (fun pt ↦
      mixedPartial p q (kantorovichHermiteOp d n w φ ψ f) pt - mixedPartial p q f pt)) ≤
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ multiBoxVec q, ENNReal.ofReal (S a b) := by
    refine (ENNReal.ofReal_le_ofReal hsup_real).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hS_nn _ _]
    exact Finset.sum_congr rfl fun a _ ↦ ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hS_nn a _
  refine hof.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  have ha_le : a ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have hb_le : b ≤ q := mem_multiBoxVec_le hb
  have hbm : multiAbs b ≤ multiAbs q := Finset.sum_le_sum fun i _ ↦ hb_le i
  have hord : (p - a) + multiAbs (q - b) ≤ n := by rw [multiAbs_sub hb_le]; omega
  have hf_mp : IsMixedCu d (m' a b) (mixedPartial (p - a) (q - b) f) := by
    simpa only [m', multiAbs_sub hb_le, show p - a + (multiAbs q - multiAbs b) =
      p + multiAbs q - a - multiAbs b by omega] using hf.mixedPartial hord
  have hce : ENNReal.ofReal (supNorm (centeredError d (m' a b) w (iteratedDeriv a φ)
      (fun i ↦ iteratedDeriv (b i) (ψ i)) (mixedPartial (p - a) (q - b) f))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (((m' a b : ℕ) : ℤ) - (d + 1)) / w ^ m' a b) *
        ∑ l ∈ Finset.range (m' a b + 1), ∑ j ∈ multiBox d (m' a b),
          if l + multiAbs j = m' a b then
            ENNReal.ofReal ((1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
              modulusOfContinuity (mixedPartial (l + p - a) (j + q - b) f)
                (1 / w) (fun _ ↦ 1 / w)) *
              eMom4 (iteratedDeriv a φ) l * ∏ i : Fin d, eMom4 (iteratedDeriv (b i) (ψ i)) (j i)
          else 0 := by
    have hraw : ENNReal.ofReal (supNorm (centeredError d (m' a b) w (iteratedDeriv a φ)
        (fun i ↦ iteratedDeriv (b i) (ψ i)) (mixedPartial (p - a) (q - b) f))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (((m' a b : ℕ) : ℤ) - (d + 1)) / w ^ m' a b) *
          ∑ l ∈ Finset.range (m' a b + 1), ∑ j ∈ multiBox d (m' a b),
            if l + multiAbs j = m' a b then
              ENNReal.ofReal ((1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                modulusOfContinuity (mixedPartial l j (mixedPartial (p - a) (q - b) f))
                  (1 / w) (fun _ ↦ 1 / w)) *
                eMom4 (iteratedDeriv a φ) l *
                ∏ i : Fin d, eMom4 (iteratedDeriv (b i) (ψ i)) (j i)
            else 0 := by
      by_cases hab : a = 0 ∧ b = 0
      · rcases hab with ⟨rfl, rfl⟩
        simpa only [iteratedDeriv_zero, Pi.zero_apply] using
          ennreal_supNorm_centeredError_le_of_fin hw (Nat.sub_le n _) hφ_ker.2.2
            (fun i ↦ (hψ_ker i).2.2) hφ1 hψ1 hf_mp
      · exact ennreal_supNorm_centeredError_le hw
          (hasMomentSeries_iteratedDeriv_of_le (r := m' a b) hφ_ker.2.2 hφ_mom
            (by omega) (Nat.sub_le n _))
          (fun i ↦ hasMomentSeries_iteratedDeriv_of_le (r := m' a b) (hψ_ker i).2.2 (hψ_mom i)
            ((le_multiAbs b i).trans (by omega)) (Nat.sub_le n _))
          hf_mp
    refine hraw.trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hlj
    · have hord_tot : l + (p - a) + multiAbs (j + (q - b)) ≤ n := by
        rw [multiAbs_add, multiAbs_sub hb_le]; dsimp only [m'] at hlj; omega
      rw [mixedPartial_add_sub hf.1 ha_le hb_le hord_tot]
    · rfl
  have hmul := mul_le_mul' (le_refl (ENNReal.ofReal ((p.choose a : ℝ) *
    (multiChoose q b : ℝ) * w ^ (a + multiAbs b)))) hce
  have hcoef : ENNReal.ofReal ((p.choose a : ℝ) * (multiChoose q b : ℝ) * w ^ (a + multiAbs b)) *
      ENNReal.ofReal ((2 : ℝ) ^ (((m' a b : ℕ) : ℤ) - (d + 1)) / w ^ m' a b) =
      ENNReal.ofReal (1 / w ^ (n - (p + multiAbs q))) *
        ENNReal.ofReal ((p.choose a : ℝ) * (multiChoose q b : ℝ) *
          (2 : ℝ) ^ (((m' a b : ℕ) : ℤ) - (d + 1))) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hexp : m' a b = (n - (p + multiAbs q)) + (a + multiAbs b) := by
      dsimp only [m']; omega
    rw [hexp, pow_add]
    have hw1 : w ^ (n - (p + multiAbs q)) ≠ 0 := (pow_pos hw _).ne'
    have hw2 : w ^ (a + multiAbs b) ≠ 0 := (pow_pos hw _).ne'
    field_simp; ring
  refine (le_of_eq ?_).trans (hmul.trans_eq ?_)
  · dsimp only [S]; rw [ENNReal.ofReal_mul (by positivity)]
  · rw [← mul_assoc, hcoef, mul_assoc]

/-- Real-valued simultaneous quantitative approximation rate in terms of `modulusOfContinuity`
and real discrete absolute moments `absMoment`. -/
theorem thm5_real {d n : ℕ} {w : ℝ} (hw : 0 < w) {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ n φ)
    (hφ_bdd : ∀ q ≤ n, IsContinuousBounded (iteratedDeriv q φ))
    (hψ_cd : ∀ i : Fin d, ContDiff ℝ n (ψ i))
    (hψ_bdd : ∀ i : Fin d, ∀ q ≤ n, IsContinuousBounded (iteratedDeriv q (ψ i)))
    (hφ_ker : IsKernelOfOrder φ n) (hψ_ker : ∀ i : Fin d, IsKernelOfOrder (ψ i) n)
    (hφ_mom : ∀ l, 1 ≤ l → l ≤ n → HasMomentSeries (iteratedDeriv l φ) n)
    (hψ_mom : ∀ i : Fin d, ∀ l, 1 ≤ l → l ≤ n → HasMomentSeries (iteratedDeriv l (ψ i)) n)
    (hφ1 : eAbsMoment φ (n + 1) < ∞) (hψ1 : ∀ i : Fin d, eAbsMoment (ψ i) (n + 1) < ∞)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f)
    {p : ℕ} {q : Fin d → ℕ} (hpq : p + multiAbs q ≤ n)
    (hφa1 : ∀ a, 1 ≤ a → a ≤ p → eAbsMoment (iteratedDeriv a φ) (n + 1) < ∞)
    (hψb1 : ∀ i : Fin d, ∀ b, 1 ≤ b → b ≤ q i → eAbsMoment (iteratedDeriv b (ψ i)) (n + 1) < ∞) :
    supNorm (fun pt ↦
      mixedPartial p q (kantorovichHermiteOp d n w φ ψ f) pt - mixedPartial p q f pt) ≤
    (1 / w ^ (n - (p + multiAbs q))) *
      ∑ a ∈ Finset.range (p + 1),
        ∑ b ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (q i + 1)),
          (p.choose a : ℝ) * (multiChoose q b : ℝ) *
            (2 : ℝ) ^ (((n - (p + multiAbs q - a - multiAbs b) : ℕ) : ℤ) - (d + 1)) *
            ∑ l ∈ Finset.range (n - (p + multiAbs q - a - multiAbs b) + 1),
              ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦
                  Finset.range (n - (p + multiAbs q - a - multiAbs b) + 1)),
                if l + multiAbs j = n - (p + multiAbs q - a - multiAbs b) then
                  (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                    modulusOfContinuity (mixedPartial (l + p - a) (j + q - b) f)
                      (1 / w) (fun _ ↦ 1 / w) *
                    (absMoment (iteratedDeriv a φ) (l + 1) +
                      2 * absMoment (iteratedDeriv a φ) l +
                      absMoment (iteratedDeriv a φ) 1 +
                      2 * absMoment (iteratedDeriv a φ) 0) *
                    ∏ i : Fin d, (absMoment (iteratedDeriv (b i) (ψ i)) (j i + 1) +
                      2 * absMoment (iteratedDeriv (b i) (ψ i)) (j i) +
                      absMoment (iteratedDeriv (b i) (ψ i)) 1 +
                      2 * absMoment (iteratedDeriv (b i) (ψ i)) 0)
                else 0 := by
  let m' (a : ℕ) (b : Fin d → ℕ) : ℕ := n - (p + multiAbs q - a - multiAbs b)
  let inner (a : ℕ) (b : Fin d → ℕ) (l : ℕ) (j : Fin d → ℕ) : ℝ :=
    if l + multiAbs j = m' a b then
      (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
        modulusOfContinuity (mixedPartial (l + p - a) (j + q - b) f) (1 / w) (fun _ ↦ 1 / w) *
        mom4 (iteratedDeriv a φ) l * ∏ i : Fin d, mom4 (iteratedDeriv (b i) (ψ i)) (j i)
    else 0
  have hinner_nn a b l j : 0 ≤ inner a b l j := by
    dsimp only [inner]; split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (modulusOfContinuity_nonneg _ _ _)) (mom4_nonneg _ _))
        (Finset.prod_nonneg fun _ _ ↦ mom4_nonneg _ _)
    · exact le_rfl
  let outer (a : ℕ) (b : Fin d → ℕ) : ℝ :=
    (p.choose a : ℝ) * (multiChoose q b : ℝ) *
      (2 : ℝ) ^ (((m' a b : ℕ) : ℤ) - (d + 1)) *
      ∑ l ∈ Finset.range (m' a b + 1), ∑ j ∈ multiBox d (m' a b), inner a b l j
  have houter_nn a b : 0 ≤ outer a b := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ hinner_nn a b l j)
  let rhs : ℝ := (1 / w ^ (n - (p + multiAbs q))) *
    ∑ a ∈ Finset.range (p + 1), ∑ b ∈ multiBoxVec q, outer a b
  have hrhs_nn : 0 ≤ rhs := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ houter_nn a b)
  have hrew : ENNReal.ofReal (1 / w ^ (n - (p + multiAbs q))) *
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ multiBoxVec q,
        ENNReal.ofReal ((p.choose a : ℝ) * (multiChoose q b : ℝ) *
          (2 : ℝ) ^ (((m' a b : ℕ) : ℤ) - (d + 1))) *
          ∑ l ∈ Finset.range (m' a b + 1), ∑ j ∈ multiBox d (m' a b),
            (if l + multiAbs j = m' a b then
              ENNReal.ofReal ((1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                modulusOfContinuity (mixedPartial (l + p - a) (j + q - b) f)
                  (1 / w) (fun _ ↦ 1 / w)) *
                eMom4 (iteratedDeriv a φ) l * ∏ i : Fin d, eMom4 (iteratedDeriv (b i) (ψ i)) (j i)
            else 0) = ENNReal.ofReal rhs := by
    dsimp only [rhs]
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ houter_nn _ _]
    congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ houter_nn a _]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have ha_le : a ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hb_le : b ≤ q := mem_multiBoxVec_le hb
    have hbm : multiAbs b ≤ multiAbs q := Finset.sum_le_sum fun i _ ↦ hb_le i
    have hφa_fin : eAbsMoment (iteratedDeriv a φ) (n + 1) < ∞ := by
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · simpa only [iteratedDeriv_zero] using hφ1
      · exact hφa1 a ha0 ha_le
    have hψb_fin (i : Fin d) : eAbsMoment (iteratedDeriv (b i) (ψ i)) (n + 1) < ∞ := by
      rcases Nat.eq_zero_or_pos (b i) with hb0 | hb0
      · simpa only [hb0, iteratedDeriv_zero] using hψ1 i
      · exact hψb1 i (b i) hb0 (hb_le i)
    have houter : ENNReal.ofReal (outer a b) =
        ENNReal.ofReal ((p.choose a : ℝ) * (multiChoose q b : ℝ) *
          (2 : ℝ) ^ (((m' a b : ℕ) : ℤ) - (d + 1))) *
          ∑ l ∈ Finset.range (m' a b + 1), ∑ j ∈ multiBox d (m' a b),
            (if l + multiAbs j = m' a b then
              ENNReal.ofReal ((1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                modulusOfContinuity (mixedPartial (l + p - a) (j + q - b) f)
                  (1 / w) (fun _ ↦ 1 / w)) *
                eMom4 (iteratedDeriv a φ) l *
                ∏ i : Fin d, eMom4 (iteratedDeriv (b i) (ψ i)) (j i)
            else 0) := by
      dsimp only [outer]
      rw [ENNReal.ofReal_mul (p := (p.choose a : ℝ) * (multiChoose q b : ℝ) *
          (2 : ℝ) ^ (((m' a b : ℕ) : ℤ) - (d + 1))) (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hinner_nn a b _ _]
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hinner_nn a b l _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [inner]; split_ifs with hlj
      · have hm_a := ofReal_mom4 (by dsimp only [m'] at hlj; omega : l ≤ n) hφa_fin
          (hφ_bdd a (by omega)).2
        have hm_b : ENNReal.ofReal (∏ i : Fin d, mom4 (iteratedDeriv (b i) (ψ i)) (j i)) =
            ∏ i : Fin d, eMom4 (iteratedDeriv (b i) (ψ i)) (j i) := by
          rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ mom4_nonneg _ _]
          exact Finset.prod_congr rfl fun i _ ↦ ofReal_mom4
            (by have := le_multiAbs j i; dsimp only [m'] at hlj; omega : j i ≤ n)
            (hψb_fin i) (hψ_bdd i (b i) (by have := le_multiAbs b i; omega)).2
        rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity)
            (modulusOfContinuity_nonneg _ _ _)) (mom4_nonneg _ _)),
          ENNReal.ofReal_mul (mul_nonneg (by positivity) (modulusOfContinuity_nonneg _ _ _)),
          hm_a, hm_b]
      · exact ENNReal.ofReal_zero
    exact houter.symm
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).1
    ((thm5 hw hφ_cd hφ_bdd hψ_cd hψ_bdd hφ_ker hψ_ker hφ_mom hψ_mom hφ1 hψ1 hf hpq).trans_eq
      hrew)

/-- Simultaneous Voronovskaja-type asymptotic formula for mixed partial derivatives of
`kantorovichHermiteOp` on `IsMixedCb d (n + 1)` when kernels have order `n + 1` and constant
discrete algebraic moments up to order `n + 1`. -/
theorem thm6 {d n : ℕ} {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ n φ)
    (hφ_bdd : ∀ q ≤ n, IsContinuousBounded (iteratedDeriv q φ))
    (hψ_cd : ∀ i : Fin d, ContDiff ℝ n (ψ i))
    (hψ_bdd : ∀ i : Fin d, ∀ q ≤ n, IsContinuousBounded (iteratedDeriv q (ψ i)))
    (hφ_ker : IsKernelOfOrder φ (n + 1)) (hψ_ker : ∀ i : Fin d, IsKernelOfOrder (ψ i) (n + 1))
    (hφ_mom : ∀ l, 1 ≤ l → l ≤ n → HasMomentSeries (iteratedDeriv l φ) (n + 1))
    (hψ_mom : ∀ i : Fin d, ∀ l, 1 ≤ l → l ≤ n → HasMomentSeries (iteratedDeriv l (ψ i)) (n + 1))
    (hφ_const : ∀ r ≤ n + 1, ∃ c : ℝ, ∀ u : ℝ, algMoment φ r u = c)
    (hψ_const : ∀ i : Fin d, ∀ r ≤ n + 1, ∃ c : ℝ, ∀ u : ℝ, algMoment (ψ i) r u = c)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCb d (n + 1) f)
    {p : ℕ} {q : Fin d → ℕ} (hpq : p + multiAbs q ≤ n)
    (pt : ℝ × EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun w ↦ w ^ (n - (p + multiAbs q) + 1) *
      (mixedPartial p q (kantorovichHermiteOp d n w φ ψ f) pt - mixedPartial p q f pt))
      Filter.atTop (𝓝 (∑ a ∈ Finset.range (p + 1),
        ∑ b ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (q i + 1)),
          (p.choose a : ℝ) * (multiChoose q b : ℝ) *
            ∑ l ∈ Finset.range (n - (p + multiAbs q - a - multiAbs b) + 2),
              ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦
                  Finset.range (n - (p + multiAbs q - a - multiAbs b) + 2)),
                if l + multiAbs j = n - (p + multiAbs q - a - multiAbs b) + 1 then
                  ((-1 : ℝ) ^ (n - (p + multiAbs q - a - multiAbs b)) /
                    ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                  (∑ c ∈ Finset.range (l + 1),
                    ∑ d' ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (j i + 1)),
                      (l.choose c : ℝ) * (multiChoose j d' : ℝ) *
                      (algMoment (iteratedDeriv a φ) c 0 / ((l - c + 1 : ℕ) : ℝ)) *
                      ∏ i : Fin d, (algMoment (iteratedDeriv (b i) (ψ i)) (d' i) 0 /
                        ((j i - d' i + 1 : ℕ) : ℝ))) *
                  mixedPartial (l + p - a) (j + q - b) f pt
                else 0)) := by
  let m' (a : ℕ) (b : Fin d → ℕ) : ℕ := n - (p + multiAbs q - a - multiAbs b)
  let L (a : ℕ) (b : Fin d → ℕ) : ℝ :=
    (p.choose a : ℝ) * (multiChoose q b : ℝ) *
      voronovskajaLimit d (m' a b) (fun c ↦ algMoment (iteratedDeriv a φ) c 0)
        (fun i r ↦ algMoment (iteratedDeriv (b i) (ψ i)) r 0) (mixedPartial (p - a) (q - b) f) pt
  have hterm_tend (a : ℕ) (ha : a ∈ Finset.range (p + 1)) (b : Fin d → ℕ) (hb : b ∈ multiBoxVec q) :
      Tendsto (fun w ↦ (p.choose a : ℝ) * (multiChoose q b : ℝ) * (w ^ (m' a b + 1) *
        centeredError d (m' a b) w (iteratedDeriv a φ)
          (fun i ↦ iteratedDeriv (b i) (ψ i)) (mixedPartial (p - a) (q - b) f) pt))
        Filter.atTop (𝓝 (L a b)) := by
    have ha_le : a ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hb_le : b ≤ q := mem_multiBoxVec_le hb
    have hbm : multiAbs b ≤ multiAbs q := Finset.sum_le_sum fun i _ ↦ hb_le i
    have hord : (p - a) + multiAbs (q - b) ≤ n := by rw [multiAbs_sub hb_le]; omega
    have hg_mom := hasMomentSeries_iteratedDeriv_of_le (r := m' a b + 1) hφ_ker.2.2 hφ_mom
      (by omega : a ≤ n) (by dsimp only [m']; omega : m' a b + 1 ≤ n + 1)
    have hh_mom (i : Fin d) := hasMomentSeries_iteratedDeriv_of_le (r := m' a b + 1)
      (hψ_ker i).2.2 (hψ_mom i) ((le_multiAbs b i).trans (by omega))
      (by dsimp only [m']; omega : m' a b + 1 ≤ n + 1)
    have hg_const (r : ℕ) (hr : r ≤ m' a b + 1) :
        ∃ c : ℝ, ∀ u : ℝ, algMoment (iteratedDeriv a φ) r u = c :=
      algMoment_iteratedDeriv_const hφ_ker hφ_cd hφ_mom hφ_const (by omega)
        (by dsimp only [m'] at hr; omega)
    have hh_const (i : Fin d) (r : ℕ) (hr : r ≤ m' a b + 1) :
        ∃ c : ℝ, ∀ u : ℝ, algMoment (iteratedDeriv (b i) (ψ i)) r u = c :=
      algMoment_iteratedDeriv_const (hψ_ker i) (hψ_cd i) (hψ_mom i) (hψ_const i)
        ((le_multiAbs b i).trans (by omega)) (by dsimp only [m'] at hr; omega)
    have hf_mp : IsMixedCb d (m' a b + 1) (mixedPartial (p - a) (q - b) f) := by
      simpa only [m', multiAbs_sub hb_le, show (n + 1) - (p - a + (multiAbs q - multiAbs b)) =
        n - (p + multiAbs q - a - multiAbs b) + 1 by omega] using
        hf.mixedPartial (hord.trans (Nat.le_succ n))
    exact (tendsto_wn_succ_mul_centeredError hg_mom hh_mom hg_const hh_const hf_mp pt).const_mul
      ((p.choose a : ℝ) * (multiChoose q b : ℝ))
  have hsum_tend : Tendsto (fun w ↦ ∑ a ∈ Finset.range (p + 1), ∑ b ∈ multiBoxVec q,
      (p.choose a : ℝ) * (multiChoose q b : ℝ) * (w ^ (m' a b + 1) *
        centeredError d (m' a b) w (iteratedDeriv a φ)
          (fun i ↦ iteratedDeriv (b i) (ψ i)) (mixedPartial (p - a) (q - b) f) pt))
      Filter.atTop (𝓝 (∑ a ∈ Finset.range (p + 1), ∑ b ∈ multiBoxVec q, L a b)) :=
    tendsto_finsetSum _ fun a ha ↦ tendsto_finsetSum _ fun b hb ↦ hterm_tend a ha b hb
  have hlim_eq : (∑ a ∈ Finset.range (p + 1), ∑ b ∈ multiBoxVec q, L a b) =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ multiBoxVec q, (p.choose a : ℝ) * (multiChoose q b : ℝ) *
        ∑ l ∈ Finset.range (m' a b + 2), ∑ j ∈ multiBox d (m' a b + 1),
          if l + multiAbs j = m' a b + 1 then
            ((-1 : ℝ) ^ (m' a b) / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
              (∑ c ∈ Finset.range (l + 1),
                ∑ d' ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (j i + 1)),
                  (l.choose c : ℝ) * (multiChoose j d' : ℝ) *
                  (algMoment (iteratedDeriv a φ) c 0 / ((l - c + 1 : ℕ) : ℝ)) *
                  ∏ i : Fin d, (algMoment (iteratedDeriv (b i) (ψ i)) (d' i) 0 /
                    ((j i - d' i + 1 : ℕ) : ℝ))) *
              mixedPartial (l + p - a) (j + q - b) f pt
          else 0 := by
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    have ha_le : a ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hb_le : b ≤ q := mem_multiBoxVec_le hb
    have hbm : multiAbs b ≤ multiAbs q := Finset.sum_le_sum fun i _ ↦ hb_le i
    dsimp only [L]
    rw [voronovskajaLimit_def]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hlj
    · have hord_tot : l + (p - a) + multiAbs (j + (q - b)) ≤ n + 1 := by
        rw [multiAbs_add, multiAbs_sub hb_le]; dsimp only [m'] at hlj; omega
      rw [mixedPartial_add_sub hf.1 ha_le hb_le hord_tot]
    · rfl
  rw [← hlim_eq]
  refine hsum_tend.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
  rw [mixedPartial_kantorovichHermiteOp_sub_eq hw hφ_cd hφ_bdd hψ_cd hψ_bdd
    (hφ_ker.mono (Nat.le_succ n)) (fun i ↦ (hψ_ker i).mono (Nat.le_succ n))
    (fun l h1 hl ↦ (hφ_mom l h1 hl).mono (Nat.le_succ n))
    (fun i l h1 hl ↦ (hψ_mom i l h1 hl).mono (Nat.le_succ n))
    hf.isMixedCu_of_lt hpq pt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have ha_le : a ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have hb_le : b ≤ q := mem_multiBoxVec_le hb
  have hbm : multiAbs b ≤ multiAbs q := Finset.sum_le_sum fun i _ ↦ hb_le i
  have hexp : n - (p + multiAbs q) + 1 + (a + multiAbs b) = m' a b + 1 := by
    dsimp only [m']; omega
  rw [show w ^ (n - (p + multiAbs q) + 1) * ((p.choose a : ℝ) * (multiChoose q b : ℝ) *
      w ^ (a + multiAbs b) * centeredError d (m' a b) w (iteratedDeriv a φ)
        (fun i ↦ iteratedDeriv (b i) (ψ i)) (mixedPartial (p - a) (q - b) f) pt) =
      (p.choose a : ℝ) * (multiChoose q b : ℝ) * (w ^ (n - (p + multiAbs q) + 1 +
        (a + multiAbs b)) * centeredError d (m' a b) w (iteratedDeriv a φ)
        (fun i ↦ iteratedDeriv (b i) (ψ i)) (mixedPartial (p - a) (q - b) f) pt) by
      rw [pow_add]; ring, hexp]

end Papers.arxiv_2506_02468

end
