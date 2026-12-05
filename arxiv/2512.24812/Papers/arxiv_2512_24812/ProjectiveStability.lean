module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Castorrini and Théophile Dolmaire,
   "Four collapsing one-dimensional particles: a dynamical system approach of the spherical
   billiard reduction", arXiv:2512.24812 (v2), https://arxiv.org/abs/2512.24812. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2512_24812.Palindromic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Three-Dimensional Projective-Linear Stability (Sufficiency and Necessity)

Sufficiency (`isLocallyStableWordPoint_of_dominant_eig`), necessity
(`IsLocallyStableWordPoint.dominant_eigenvalue`), and palindromic half-period spectral dominance
necessity (`IsLocallyStableWordPoint.palindromic_neg_dominant_eig`) for periodic orbits of the
spherical $\mathfrak{b}$-to-$\mathfrak{b}$ mapping on $X$ for Castorrini & Dolmaire,
`arXiv:2512.24812v2` (under standard Lean axioms). Source discrepancies: none.
-/

@[expose] public section
open Filter Matrix Polynomial
open scoped Matrix RealInnerProductSpace Topology
namespace Papers.arxiv_2512_24812
noncomputable section
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### Three-dimensional projective-linear stability (sufficiency and necessity) -/

private def recSeqCD (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | m + 1 => ((recSeqCD a b m).2 - a * (recSeqCD a b m).1, -b * (recSeqCD a b m).1)
private lemma tendsto_recSeqCD {a b : ℝ} (hb : b < 1) (ha : |a| < 1 + b) : Tendsto (fun m ↦
    (recSeqCD a b m).1) atTop (nhds 0) ∧ Tendsto (fun m ↦ (recSeqCD a b m).2) atTop (nhds 0) := by
  have hdisk : ∀ z : ℂ, z ^ 2 + (a : ℂ) * z + (b : ℂ) = 0 → ‖z‖ < 1 := by
    rw [quadratic_roots_norm_lt_iff zero_lt_one]; simpa using ⟨hb, ha⟩
  obtain ⟨z₁, z₂, hsum, hprod, hiff, _, _⟩ := quad_complex_roots a b; set s := max ‖z₁‖ ‖z₂‖
  have hs0 : 0 ≤ s := (norm_nonneg z₁).trans (le_max_left _ _)
  have hs1 : s < 1 := max_lt (hdisk _ ((hiff _).mpr (.inl rfl))) (hdisk _ ((hiff _).mpr (.inr rfl)))
  have hstep (m : ℕ) : ((recSeqCD a b (m + 1)).1 : ℂ) - z₁ * ((recSeqCD a b m).1 : ℂ) = z₂ ^ m :=
    Nat.rec (by simp [recSeqCD]) (fun m ih ↦ by
      rw [show ((recSeqCD a b (m + 2)).1 : ℂ) = (z₁ + z₂) * ((recSeqCD a b (m + 1)).1 : ℂ) - z₁ *
        z₂ * ((recSeqCD a b m).1 : ℂ) by rw [hsum, hprod]; simp [recSeqCD]; ring, pow_succ', ← ih]
      ring) m
  have hbd (m : ℕ) : |(recSeqCD a b (m + 1)).1| ≤ ((m : ℝ) + 1) * s ^ m := Nat.rec
    (by simp [recSeqCD]) (fun k ih ↦ by
      have hn := (norm_add_le (z₁ * ((recSeqCD a b (k + 1)).1 : ℂ)) (z₂ ^ (k + 1))).trans_eq' (by
        rw [show z₁ * ((recSeqCD a b (k + 1)).1 : ℂ) + z₂ ^ (k + 1) = ((recSeqCD a b (k + 2)).1 :
          ℂ) by linear_combination -(hstep (k + 1)), Complex.norm_real, Real.norm_eq_abs])
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow] at hn
      have h1 : ‖z₁‖ * |(recSeqCD a b (k + 1)).1| ≤ ((k : ℝ) + 1) * s ^ (k + 1) :=
        (mul_le_mul (le_max_left ‖z₁‖ ‖z₂‖) ih (abs_nonneg _) hs0).trans_eq
          (by change s * (((k : ℝ) + 1) * s ^ k) = _; rw [pow_succ']; ring)
      have h2 : ‖z₂‖ ^ (k + 1) ≤ s ^ (k + 1) :=
        pow_le_pow_left₀ (norm_nonneg z₂) (le_max_right ‖z₁‖ ‖z₂‖) (k + 1)
      rw [show k.succ + 1 = k + 2 from rfl, Nat.succ_eq_add_one]; push_cast; linarith) m
  have hc : Tendsto (fun m ↦ (recSeqCD a b m).1) atTop (nhds 0) := by
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_zero_iff_norm_tendsto_zero]
    have ht0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * s ^ m) atTop (nhds 0) := by
      simpa [add_mul] using (tendsto_self_mul_const_pow_of_lt_one hs0 hs1).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ by simpa [Real.norm_eq_abs] using hbd m) ht0
  exact ⟨hc, by rw [← tendsto_add_atTop_iff_nat 1]; simpa [recSeqCD] using hc.const_mul (-b)⟩
private lemma norm_unit_lip {u₀ z : Vec3} (hu₀ : ‖u₀‖ = 1) (hz : ‖z - u₀‖ < 1 / 2) :
    ‖‖z‖⁻¹ • z - u₀‖ ≤ 4 * ‖z - u₀‖ := by
  have hzn : (2 : ℝ)⁻¹ < ‖z‖ := by
    have := norm_sub_norm_le u₀ z; rw [hu₀, norm_sub_rev] at this; norm_num at hz ⊢; linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  rw [show ‖z‖⁻¹ • z - u₀ = ‖z‖⁻¹ • ((z - u₀) + (1 - ‖z‖) • u₀) by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hz_pos.ne']; ring, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos)]
  have habs : |1 - ‖z‖| ≤ ‖z - u₀‖ := by rw [abs_sub_comm, ← hu₀]; exact abs_norm_sub_norm_le z u₀
  have hinv : ‖z‖⁻¹ ≤ 2 := (inv_le_comm₀ hz_pos zero_lt_two).mpr hzn.le
  have htri := norm_add_le (z - u₀) ((1 - ‖z‖) • u₀)
  simp only [norm_smul, Real.norm_eq_abs, hu₀, mul_one] at htri
  nlinarith [norm_nonneg ((z - u₀) + (1 - ‖z‖) • u₀)]
private lemma trace_of_charpoly_factor {N : M3} {r₁ s₁ t₁ : ℝ} (hN : N.charpoly = (X - C r₁) * (X ^
    2 + C s₁ * X + C t₁)) : N.trace = r₁ - s₁ := by
  have hc2 := Matrix.trace_eq_neg_charpoly_coeff N; rw [Fintype.card_fin, hN] at hc2
  rw [show (X - C r₁) * (X ^ 2 + C s₁ * X + C t₁) = (⟨1, s₁ - r₁, t₁ - r₁ * s₁, -r₁ * t₁⟩ :
      Cubic ℝ).toPoly by dsimp [Cubic.toPoly]; simp only [map_one, map_sub, map_mul, map_neg]; ring,
    Cubic.coeff_eq_b] at hc2; linarith
private lemma idempotent_trace_one_rank_one {P : M3} {u₀ : Vec3} (hP2 : P * P = P)
    (htr : P.trace = 1) (hu₀_n : ‖u₀‖ = 1) (hPu₀ : matAct P u₀ = u₀) (v : Vec3) :
    matAct P v = ⟪u₀, matAct P v⟫ • u₀ := by
  by_contra hne; set y := matAct P v - ⟪u₀, matAct P v⟫ • u₀
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set e₂ := ‖y‖⁻¹ • y; have he₂_n : ‖e₂‖ = 1 := by simp [e₂, norm_smul, inv_mul_cancel₀ hy_pos.ne']
  have hPe₂ : matAct P e₂ = e₂ := by simp [e₂, y, matAct_smul, matAct_sub, ← matAct_mul, hP2, hPu₀]
  have hue : ⟪u₀, e₂⟫ = 0 := by simp [e₂, y, inner_smul_right, inner_sub_right, hu₀_n]
  set e₃ := euclidCross u₀ e₂; have he₃ : ‖e₃‖ ^ 2 = 1 := by
    have h1 := norm_sq_eq_sum u₀; have h2 := norm_sq_eq_sum e₂; have h3 := inner_eq_sum u₀ e₂
    rw [hu₀_n, one_pow] at h1; rw [he₂_n, one_pow] at h2; rw [hue] at h3; rw [norm_sq_eq_sum]
    simp only [e₃, euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two]
    linear_combination (u₀ 0 ^ 2 + u₀ 1 ^ 2 + u₀ 2 ^ 2) * h2.symm + h1.symm -
      (u₀ 0 * e₂ 0 + u₀ 1 * e₂ 1 + u₀ 2 * e₂ 2) * h3.symm
  let vec : Fin 3 → Vec3 := ![u₀, e₂, e₃]; let Q : M3 := Matrix.of fun i j ↦ vec j i
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp (by ext i j; rw [show (Qᵀ * Q) i j = ⟪vec i,
    vec j⟫ by rw [inner_eq_sum, Matrix.mul_apply, Fin.sum_univ_three]; rfl]; fin_cases i <;>
    fin_cases j <;> simp [vec, e₃, hu₀_n, he₂_n, he₃, hue, real_inner_comm])
  set B := Qᵀ * P * Q; have hBe (i j : Fin 3) : B i j = ⟪vec i, matAct P (vec j)⟫ := by
    rw [inner_eq_sum, matAct_apply_zero, matAct_apply_one, matAct_apply_two]; dsimp [B]
    rw [Matrix.mul_assoc]; simp [Matrix.mul_apply, Fin.sum_univ_three, Q]
  have hB22 : (B * B) 2 2 = B 2 2 := by
    dsimp [B]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᵀ (P * Q), hQQt, Matrix.one_mul, ← Matrix.mul_assoc P P Q, hP2]
  have hBtr : B 0 0 + B 1 1 + B 2 2 = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_three] using show B.trace = 1 by
      dsimp [B]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQQt, Matrix.one_mul, htr]
  have hB0 : B 0 0 = 1 ∧ B 1 1 = 1 ∧ B 2 0 = 0 ∧ B 2 1 = 0 := by refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [hBe] <;> simp [vec, e₃, hPu₀, hPe₂, hu₀_n, he₂_n, real_inner_comm]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, hB0.2.2.1, hB0.2.2.2, zero_mul, zero_add] at hB22
  nlinarith [sq_nonneg (B 2 2)]

/-- **Sufficiency for 3D projective-linear local stability**: if a unit vector $u_0$ follows $w
\neq []$ and is a positive eigenvector of $M = P_w$ for $\mu_0 > 0$ whose remaining two
characteristic roots have modulus $< \mu_0$, then $u_0$ is locally asymptotically stable on $X$. -/
theorem isLocallyStableWordPoint_of_dominant_eig {r μ₀ p q : ℝ} {w : List BranchSymbol} {u₀ : Vec3}
    (hr : 0 < r) (hw : w ≠ []) (hu₀_n : ‖u₀‖ = 1) (hfw : FollowsWord r w u₀) (heig : matAct
    (wordMatrix r w) u₀ = μ₀ • u₀) (hμ₀ : 0 < μ₀) (hcp : (wordMatrix r w).charpoly = (X - C μ₀) *
    (X ^ 2 + C p * X + C q)) (hdom : ∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → ‖z‖ < μ₀) :
    IsLocallyStableWordPoint r w u₀ := by
  obtain ⟨hq, hp_abs⟩ := (quadratic_roots_norm_lt_iff hμ₀).mp hdom; set M := wordMatrix r w
  set A : M3 := μ₀⁻¹ • M; set a := p / μ₀; set b := q / μ₀ ^ 2
  have hb1 : b < 1 := (div_lt_one (sq_pos_of_pos hμ₀)).mpr hq; have ha1 : |a| < 1 + b := by
    dsimp [a, b]; rw [abs_div, abs_of_pos hμ₀, div_lt_iff₀ hμ₀]
    exact ((lt_div_iff₀ hμ₀).mpr hp_abs).trans_eq (by field_simp [hμ₀.ne'])
  have hs_pos : 0 < 1 + a + b := by linarith [neg_le_abs a]
  set P : M3 := (1 + a + b)⁻¹ • (A ^ 2 + a • A + b • 1)
  have hAu₀ : matAct A u₀ = u₀ := by
    dsimp [A]; rw [matAct_smul_left, heig, smul_smul, inv_mul_cancel₀ hμ₀.ne', one_smul]
  have hm := Matrix.aeval_self_charpoly M; rw [hcp, map_mul] at hm; simp only [map_sub, map_add,
    map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    at hm
  have hAP : A * P = P := by
    have h0 : (A - 1) * (A ^ 2 + a • A + b • 1) = 0 := by
      have hA1 : A - 1 = μ₀⁻¹ • (M - μ₀ • 1) := by
        dsimp [A]; rw [smul_sub, smul_smul, inv_mul_cancel₀ hμ₀.ne', one_smul]
      have hA2 : A ^ 2 + a • A + b • 1 = (μ₀ ^ 2)⁻¹ • (M ^ 2 + p • M + q • 1) := by
        ext i j; simp only [A, a, b, pow_two, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three]; field_simp [hμ₀.ne']
      rw [hA1, hA2, Matrix.smul_mul, Matrix.mul_smul, hm, smul_zero, smul_zero]
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0; dsimp [P]; rw [Matrix.mul_smul, h0]
  have hP2 : P * P = P := by
    have h1 : (A ^ 2 + a • A + b • 1) * P = (1 + a + b) • P := by
      simp only [Matrix.add_mul, pow_two, Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul, hAP]
      ext i j; simp; ring
    dsimp [P]; rw [smul_mul_assoc, h1, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
  have hPu₀ : matAct P u₀ = u₀ := by
    dsimp [P]; rw [matAct_smul_left, matAct_add_left, matAct_add_left, pow_two, matAct_mul, hAu₀,
      hAu₀, matAct_smul_left, hAu₀, matAct_smul_left, matAct_one]
    ext i; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; field_simp [hs_pos.ne']
  have hPtr : P.trace = 1 := by
    have htn : (A ^ 2 + a • A + b • 1).trace = 1 + a + b := by
      dsimp [A, a, b]; rw [smul_pow, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
        trace_of_charpoly_factor (charpoly_sq_of_charpoly hcp), Matrix.trace_smul,
        Matrix.trace_smul, trace_of_charpoly_factor hcp, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin]; simp only [smul_eq_mul, Nat.cast_ofNat]; field_simp [hμ₀.ne']; ring
    dsimp [P]; rw [Matrix.trace_smul, htn, smul_eq_mul, inv_mul_cancel₀ hs_pos.ne']
  have hA2Q : A ^ 2 * (1 - P) = (-a) • (A * (1 - P)) + (-b) • (1 - P) := by
    have h1 : (1 + a + b) • (P * (1 - P)) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP2]; simp
    dsimp [P] at h1; rw [← smul_mul_assoc, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul] at h1
    ext i j; have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply] at hij ⊢; linarith
  have hAm_eq (m : ℕ) : A ^ m = P + (recSeqCD a b m).1 • (A * (1 - P)) +
      (recSeqCD a b m).2 • (1 - P) := by
    induction m with | zero => simp [recSeqCD] | succ k ih =>
      rw [pow_succ', ih, Matrix.mul_add, Matrix.mul_add, hAP, Matrix.mul_smul, Matrix.mul_smul,
        ← Matrix.mul_assoc A A, ← sq, hA2Q, recSeqCD]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hAm_t : Tendsto (fun m ↦ matActCLM (A ^ m)) atTop (nhds (matActCLM P)) := by
    have hlin (m : ℕ) : matActCLM (A ^ m) = matActCLM P +
        (recSeqCD a b m).1 • matActCLM (A * (1 - P)) + (recSeqCD a b m).2 • matActCLM (1 - P) := by
      ext v i; simpa [matActCLM_apply, matAct_add_left, matAct_smul_left] using
        congrArg (fun x : Vec3 ↦ x i) (congrArg (fun N ↦ matAct N v) (hAm_eq m))
    simp_rw [hlin]; obtain ⟨hc_t, hd_t⟩ := tendsto_recSeqCD hb1 ha1
    simpa using (tendsto_const_nhds.add (hc_t.smul_const (matActCLM (A * (1 - P))))).add
      (hd_t.smul_const (matActCLM (1 - P)))
  obtain ⟨B₀, hB₀⟩ := hAm_t.norm.bddAbove_range; set K := 1 + max B₀ 0; have hK : 0 < K := by
    positivity
  have hAm_d (v : Vec3) (m : ℕ) : ‖matAct (A ^ m) v - u₀‖ ≤ K * ‖v - u₀‖ := by
    have hAu : matAct (A ^ m) u₀ = u₀ := by
      simpa using matAct_pow_of_eig (lam := (1 : ℝ)) (by simpa using hAu₀) m
    conv_lhs => rw [← hAu, ← matAct_sub]
    exact ((matActCLM (A ^ m)).le_opNorm (v - u₀)).trans (mul_le_mul_of_nonneg_right
      ((le_max_of_le_left (hB₀ (Set.mem_range_self m))).trans (by dsimp [K]; linarith))
      (norm_nonneg _))
  have hu₀_o := branchCone_subset_openQuadrantCone r _ (hfw 0 (List.length_pos_iff.mpr hw))
  simp only [Function.iterate_zero, id_eq] at hu₀_o
  have hper : IsPeriodicWordPoint r w u₀ := by
    rw [isPeriodicWordPoint_iff, mem_symbolicCylinder_iff_followsWord hr,
      orientVec_eq_self_of_pos hu₀_o.1]
    refine ⟨⟨(mem_billiardDomainX_iff u₀).mpr ⟨hu₀_n, Or.inl ⟨hu₀_o.1.le, hu₀_o.2.le⟩⟩, hfw⟩,
      ?_⟩; rw [sphericalBToB_iterate_of_followsWord hu₀_n hfw, heig, norm_smul, Real.norm_eq_abs,
      abs_of_pos hμ₀, hu₀_n, mul_one, smul_smul, inv_mul_cancel₀ hμ₀.ne', one_smul]
  obtain ⟨r_fw, hr_fw, hbfw⟩ := Metric.isOpen_iff.mp (isOpen_followsWord r w) u₀ hfw
  set δ₀ := min (r_fw / (2 * K)) (1 / (4 * K))
  have hlm {x c d : ℝ} (hd : 0 < d) (h : x < c / (d * K)) : K * x < c / d :=
    (mul_lt_mul_of_pos_left h hK).trans_eq (by field_simp [hK.ne', hd.ne'])
  have hiter {v : Vec3} (hvX : v ∈ billiardDomainX) (hvd : dist v u₀ < δ₀) (m : ℕ) : (sphericalBToB
      r)^[m * w.length] v = ‖matAct (A ^ m) v‖⁻¹ • matAct (A ^ m) v := by
    have hvn : ‖v‖ = 1 := (mem_billiardDomainX_iff v).mp hvX |>.1
    have hp : (piecewiseBToB r)^[m * w.length] v = μ₀ ^ m • matAct (A ^ m) v := by
      induction m with | zero => simp | succ m ih =>
        have hd : ‖matAct (A ^ m) v - u₀‖ < r_fw := by
          linarith [(dist_eq_norm v u₀) ▸ hAm_d v m,
            hlm zero_lt_two (lt_of_lt_of_le hvd (min_le_left _ _))]
        rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih,
          piecewiseBToB_iterate_of_followsWord (followsWord_smul_of_pos (pow_pos hμ₀ m)
            (hbfw (by rw [Metric.mem_ball, dist_eq_norm]; exact hd))),
          matAct_smul, ← matAct_mul, show M * A ^ m = μ₀ • A ^ (m + 1) by
            dsimp [A]; rw [pow_succ', Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hμ₀.ne',
              one_smul], matAct_smul_left, smul_smul, ← pow_succ]
    rw [sphericalBToB_iterate_of_norm_eq_one r hvn, hp, norm_smul, Real.norm_eq_abs, abs_of_pos
      (pow_pos hμ₀ m), mul_inv, smul_smul]; congr 1; field_simp [(pow_pos hμ₀ m).ne']
  refine ⟨hper, fun ε hε ↦ ⟨min δ₀ (ε / (5 * K)), by positivity, fun v hvX hvd m ↦ ?_⟩,
    ⟨δ₀, by positivity, fun v hvX hvd ↦ ?_⟩⟩
  · rw [hiter hvX (lt_of_lt_of_le hvd (min_le_left _ _)) m, dist_eq_norm]
    have h1 := hlm (by norm_num : (0 : ℝ) < 4)
      ((lt_of_lt_of_le hvd (min_le_left _ _)).trans_le (min_le_right _ _))
    have h2 := hlm (by norm_num : (0 : ℝ) < 5) (lt_of_lt_of_le hvd (min_le_right _ _))
    have h3 := (dist_eq_norm v u₀) ▸ hAm_d v m
    linarith [norm_unit_lip hu₀_n (by linarith : ‖matAct (A ^ m) v - u₀‖ < 1 / 2)]
  · simp_rw [hiter hvX hvd]; set αv := ⟪u₀, matAct P v⟫
    have hPv : matAct P v = αv • u₀ := idempotent_trace_one_rank_one hP2 hPtr hu₀_n hPu₀ v
    have hAt : Tendsto (fun m ↦ matAct (A ^ m) v) atTop (nhds (αv • u₀)) := by
      have heval : Continuous fun L : Vec3 →L[ℝ] Vec3 ↦ L v := by fun_prop
      have h1 := (heval.tendsto (matActCLM P)).comp hAm_t
      rwa [show matActCLM P v = αv • u₀ from hPv] at h1
    have hαp : 0 < αv := by
      have h1 := (dist_eq_norm v u₀) ▸ hlm (by norm_num : (0 : ℝ) < 4) (lt_of_lt_of_le hvd
        (min_le_right _ _))
      have hPd : ‖αv • u₀ - u₀‖ ≤ K * ‖v - u₀‖ :=
        le_of_tendsto (hAt.sub_const u₀).norm (Eventually.of_forall (hAm_d v))
      rw [show αv • u₀ - u₀ = (αv - 1) • u₀ by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs, hu₀_n, mul_one] at hPd
      linarith [abs_lt.mp (hPd.trans_lt h1)]
    have hn : ‖αv • u₀‖ = αv := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hαp, hu₀_n, mul_one]
    have hsc : Tendsto (fun m ↦ ‖matAct (A ^ m) v‖⁻¹) atTop (nhds αv⁻¹) := by
      rw [← hn]; exact hAt.norm.inv₀ (by rw [hn]; exact hαp.ne')
    simpa [smul_smul, inv_mul_cancel₀ hαp.ne'] using hsc.smul hAt

private lemma not_tendsto_of_orth_lower {M : M3} {u₀ w₁ x : Vec3} {t₀ c : ℝ} (hx_ort : ⟪x, u₀⟫ = 0)
    (hc : 0 < c) (htend : Tendsto (fun m ↦ ‖matAct (M ^ m) (u₀ + t₀ • w₁)‖⁻¹ •
      matAct (M ^ m) (u₀ + t₀ • w₁)) atTop (nhds u₀))
    (hlow : ∀ᶠ m in atTop, c ≤ |⟪x, ‖matAct (M ^ m) (u₀ + t₀ • w₁)‖⁻¹ •
      matAct (M ^ m) (u₀ + t₀ • w₁)⟫|) : False :=
  absurd (ge_of_tendsto (by simpa [hx_ort] using ((tendsto_const_nhds (x := x)).inner (𝕜 := ℝ)
    htend).abs) hlow) hc.not_ge
private lemma lin_not_tendsto_of_complex {M : M3} {u₀ : Vec3} {μ₀ p q : ℝ} (hnorm : ‖u₀‖ = 1)
    (hμ₀ : 0 < μ₀) (heig : matAct M u₀ = μ₀ • u₀)
    (hcp : M.charpoly = (X - C μ₀) * (X ^ 2 + C p * X + C q)) (hdisc : p ^ 2 - 4 * q < 0)
    (hq_ge : μ₀ ^ 2 ≤ q) (hlin : ∀ w₁ : Vec3, ∃ t₀ : ℝ, 0 < t₀ ∧ Tendsto
      (fun m ↦ ‖matAct (M ^ m) (u₀ + t₀ • w₁)‖⁻¹ • matAct (M ^ m) (u₀ + t₀ • w₁))
      atTop (nhds u₀)) : False := by
  set L := M ^ 2 + p • M + q • 1
  have hqp : 0 < μ₀ ^ 2 + p * μ₀ + q := by nlinarith [sq_nonneg (μ₀ + p / 2)]
  have hLch : L * (M - μ₀ • 1) = 0 := by
    have h1 := Matrix.aeval_self_charpoly M; rw [hcp, mul_comm, map_mul] at h1
    simpa [L, Algebra.algebraMap_eq_smul_one, smul_mul_assoc] using h1
  have hLu₀ : matAct L u₀ = (μ₀ ^ 2 + p * μ₀ + q) • u₀ := by
    simp only [L, matAct_add_left, pow_two, matAct_mul, heig, matAct_smul, matAct_smul_left,
      matAct_one]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Vec3, matAct (M - μ₀ • 1) x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hM : M = μ₀ • 1 := by
      ext i j; simpa [matAct_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply,
        sub_eq_zero] using congrArg (· i) (hall (WithLp.toLp 2 (Pi.single j 1)))
    have ht1 : M.trace = 3 * μ₀ := by rw [hM]; simp [mul_comm]
    have ht2 : (M ^ 2).trace = 3 * μ₀ ^ 2 := by rw [hM, smul_pow, one_pow]; simp [mul_comm]
    nlinarith [trace_of_charpoly_factor hcp, trace_of_charpoly_factor (charpoly_sq_of_charpoly hcp)]
  set v₁ := matAct (M - μ₀ • 1) x₀; have hLm (m : ℕ) : matAct L (matAct (M ^ m) v₁) = 0 := by
    have hcomm : L * M = M * L := by simp [L, Matrix.add_mul, Matrix.mul_add, pow_two,
      Matrix.mul_assoc]
    exact Nat.rec (by dsimp [v₁]; rw [pow_zero, matAct_one, ← matAct_mul, hLch, matAct_zero_left])
      (fun m ih ↦ by rw [pow_succ', ← matAct_mul, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc,
        matAct_mul, matAct_mul, ih, matAct_zero]) m
  obtain ⟨t₀, ht₀, htend⟩ := hlin v₁; set z : ℕ → Vec3 := fun m ↦ matAct (M ^ m) (u₀ + t₀ • v₁)
  have hMz (m : ℕ) : z m = μ₀ ^ m • u₀ + t₀ • matAct (M ^ m) v₁ := by
    simp [z, matAct_add, matAct_smul, matAct_pow_of_eig heig]
  have hscale : Tendsto (fun m ↦ ‖z m‖⁻¹ * μ₀ ^ m) atTop (nhds 1) := by
    have hL := (((matActCLM L).continuous.tendsto u₀).comp htend).inner (𝕜 := ℝ)
      (tendsto_const_nhds (x := u₀))
    rw [show ⟪matActCLM L u₀, u₀⟫ = μ₀ ^ 2 + p * μ₀ + q by change ⟪matAct L u₀, u₀⟫ = _; rw [hLu₀,
      inner_smul_left, real_inner_self_eq_norm_sq, hnorm]; simp] at hL
    have hL' := (hL.congr fun m ↦ by
      change ⟪matAct L (‖z m‖⁻¹ • z m), u₀⟫ = (‖z m‖⁻¹ * μ₀ ^ m) * (μ₀ ^ 2 + p * μ₀ + q)
      rw [matAct_smul, hMz, matAct_add, matAct_smul, matAct_smul, hLu₀, hLm, smul_zero, add_zero,
        smul_smul, smul_smul, inner_smul_left, real_inner_self_eq_norm_sq, hnorm]
      simp [mul_assoc]).mul_const (μ₀ ^ 2 + p * μ₀ + q)⁻¹
    simpa [mul_assoc, mul_inv_cancel₀ hqp.ne'] using hL'
  have hMv₁ : Tendsto (fun m ↦ (μ₀ ^ m)⁻¹ • matAct (M ^ m) v₁) atTop (nhds 0) := by
    have h1 : Tendsto (fun m ↦ ‖z m‖⁻¹ • z m - (‖z m‖⁻¹ * μ₀ ^ m) • u₀) atTop (nhds 0) := by
      have ht := htend.sub (hscale.smul_const u₀); rw [one_smul, sub_self] at ht; exact ht
    have hsc := ((hscale.inv₀ one_ne_zero).mul_const t₀⁻¹).smul h1; simp only [smul_zero] at hsc
    refine hsc.congr' ?_; filter_upwards [hscale.eventually (lt_mem_nhds zero_lt_one)] with m hm
    have hzm' : ‖μ₀ ^ m • u₀ + t₀ • matAct (M ^ m) v₁‖ ≠ 0 := hMz m ▸ fun h0 ↦ by simp [h0] at hm
    rw [hMz, smul_add, smul_smul, add_sub_cancel_left, smul_smul, smul_smul]; congr 1
    field_simp [hzm', ht₀.ne', (pow_pos hμ₀ m).ne']
  set c₀ := euclidCross v₁ (matAct M v₁); have hc₀ : c₀ ≠ 0 := fun hc0 ↦ by
    have hv₁_n : 0 < ‖v₁‖ := norm_pos_iff.mpr hx₀
    have hw0 : ‖v₁‖ ^ 2 • matAct M v₁ = ⟪v₁, matAct M v₁⟫ • v₁ := by
      have hc00 := congrArg (· 0) hc0; have hc01 := congrArg (· 1) hc0
      have hc02 := congrArg (· 2) hc0; simp only [c₀, euclidCross_apply_zero,
        euclidCross_apply_one, euclidCross_apply_two, PiLp.zero_apply] at hc00 hc01 hc02
      apply vec3_ext <;> simp only [PiLp.smul_apply, smul_eq_mul, norm_sq_eq_sum, inner_eq_sum]
      · linear_combination v₁ 2 * hc01 - v₁ 1 * hc02
      · linear_combination -v₁ 2 * hc00 + v₁ 0 * hc02
      · linear_combination v₁ 1 * hc00 - v₁ 0 * hc01
    set lam := (‖v₁‖ ^ 2)⁻¹ * ⟪v₁, matAct M v₁⟫; have he : matAct M v₁ = lam • v₁ := by
      have h1 := congrArg ((‖v₁‖ ^ 2)⁻¹ • ·) hw0
      rwa [smul_smul, inv_mul_cancel₀ (sq_pos_of_pos hv₁_n).ne', one_smul, smul_smul] at h1
    have hL0 : (lam ^ 2 + p * lam + q) • v₁ = 0 := by
      rw [← hLm 0]; simp only [pow_zero, matAct_one, L, matAct_add_left, pow_two, matAct_mul, he,
        matAct_smul, matAct_smul_left]; ext i; simp [PiLp.add_apply, smul_eq_mul]; ring
    have := (smul_eq_zero.mp hL0).resolve_right hx₀; nlinarith [sq_nonneg (lam + p / 2)]
  have hwron (m : ℕ) : euclidCross (matAct (M ^ m) v₁) (matAct (M ^ (m + 1)) v₁) = q ^ m • c₀ :=
    Nat.rec (by simp [c₀]) (fun m ih ↦ by
      have hrec : matAct (M ^ (m + 2)) v₁ = (-p) • matAct (M ^ (m + 1)) v₁ - q • matAct (M ^ m)
          v₁ := by
        have h0 := hLm m; dsimp only [L] at h0
        rw [matAct_add_left, matAct_add_left, matAct_smul_left, matAct_smul_left, matAct_one,
          show matAct (M ^ 2) (matAct (M ^ m) v₁) = matAct (M ^ (m + 2)) v₁ by
            rw [← matAct_mul, ← pow_add, add_comm],
          show matAct M (matAct (M ^ m) v₁) = matAct (M ^ (m + 1)) v₁ by
            rw [← matAct_mul, ← pow_succ']] at h0
        ext i; have hi := congrArg (· i) h0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith
      rw [show euclidCross (matAct (M ^ (m + 1)) v₁) (matAct (M ^ (m + 2)) v₁) = q • euclidCross
          (matAct (M ^ m) v₁) (matAct (M ^ (m + 1)) v₁) by
        rw [hrec]; apply vec3_ext <;> (simp [PiLp.sub_apply, smul_eq_mul]; ring), ih,
        smul_smul, ← pow_succ']) m
  set y : ℕ → Vec3 := fun m ↦ (μ₀ ^ m)⁻¹ • matAct (M ^ m) v₁
  have hy1 : Tendsto (fun m ↦ y (m + 1)) atTop (nhds 0) := (tendsto_add_atTop_iff_nat 1).mpr hMv₁
  have hyc (i : Fin 3) : Tendsto (fun m ↦ y m i) atTop (nhds 0) ∧ Tendsto (fun m ↦ y (m + 1) i)
      atTop (nhds 0) := ⟨((PiLp.continuous_apply 2 _ i).tendsto 0).comp hMv₁,
      ((PiLp.continuous_apply 2 _ i).tendsto 0).comp hy1⟩
  have hcr (a b : Fin 3) : Tendsto (fun m ↦ y m a * y (m + 1) b - y m b * y (m + 1) a) atTop
      (nhds 0) := by simpa using ((hyc a).1.mul (hyc b).2).sub ((hyc b).1.mul (hyc a).2)
  have ht0 : Tendsto (fun m ↦ ‖euclidCross (y m) (y (m + 1))‖ ^ 2) atTop (nhds 0) := by
    simp_rw [norm_sq_eq_sum, euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two]
    simpa using (((hcr 1 2).pow 2).add ((hcr 2 0).pow 2)).add ((hcr 0 1).pow 2)
  have hlow (m : ℕ) : (μ₀⁻¹ * ‖c₀‖) ^ 2 ≤ ‖euclidCross (y m) (y (m + 1))‖ ^ 2 := by
    have hy_cr : euclidCross (y m) (y (m + 1)) = (μ₀⁻¹ * (q / μ₀ ^ 2) ^ m) • c₀ := by
      rw [show euclidCross (y m) (y (m + 1)) = ((μ₀ ^ m)⁻¹ * (μ₀ ^ (m + 1))⁻¹) • euclidCross
          (matAct (M ^ m) v₁) (matAct (M ^ (m + 1)) v₁) by
        apply vec3_ext <;> (simp [y, smul_eq_mul]; ring), hwron, smul_smul]; congr 1
      rw [div_pow, ← pow_mul, pow_succ, mul_inv, mul_comm (μ₀ ^ m)⁻¹]
      field_simp [hμ₀.ne', (pow_pos hμ₀ m).ne', (pow_pos hμ₀ (2 * m)).ne']
      rw [mul_comm 2 m, pow_mul, sq]; ring
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [hy_cr, norm_smul, Real.norm_eq_abs, abs_of_pos (by
      have := one_le_pow₀ ((one_le_div (sq_pos_of_pos hμ₀)).mpr hq_ge) (n := m); positivity)]
    exact mul_le_mul_of_nonneg_right ((le_mul_iff_one_le_right (inv_pos.mpr hμ₀)).mpr
      (one_le_pow₀ ((one_le_div (sq_pos_of_pos hμ₀)).mpr hq_ge))) (norm_nonneg c₀)
  exact absurd (ge_of_tendsto ht0 (Eventually.of_forall hlow))
    (sq_pos_of_pos (mul_pos (inv_pos.mpr hμ₀) (norm_pos_iff.mpr hc₀))).not_ge
private lemma lin_not_tendsto_of_real {M : M3} {u₀ : Vec3} {μ₀ μ₁ μ₂ : ℝ} (hnorm : ‖u₀‖ = 1) (hμ₀ :
    0 < μ₀) (heig : matAct M u₀ = μ₀ • u₀) (hcp : M.charpoly = (X - C μ₀) * ((X - C μ₁) * (X - C
    μ₂))) (hμ₁_ge : μ₀ ≤ |μ₁|) (hlin : ∀ w₁ : Vec3, ∃ t₀ : ℝ, 0 < t₀ ∧ Tendsto (fun m ↦ ‖matAct (M
    ^ m) (u₀ + t₀ • w₁)‖⁻¹ • matAct (M ^ m) (u₀ + t₀ • w₁)) atTop (nhds u₀)) : False := by
  have hcontra_eig {w₁ : Vec3} (hw₁ : matAct M w₁ = μ₁ • w₁) (hx_ne : w₁ - ⟪u₀, w₁⟫ • u₀ ≠ 0) :
      False := by
    set x := w₁ - ⟪u₀, w₁⟫ • u₀; have hx_ort : ⟪x, u₀⟫ = 0 := by
      rw [real_inner_comm]; simp [x, inner_sub_right, inner_smul_right, hnorm]
    have hxw : ⟪x, w₁⟫ = ‖x‖ ^ 2 := by
      conv_lhs => rw [show w₁ = x + ⟪u₀, w₁⟫ • u₀ by simp [x]]
      simp [inner_add_right, inner_smul_right, hx_ort]
    obtain ⟨t₀, ht₀, htend⟩ := hlin w₁; set z : ℕ → Vec3 := fun m ↦ matAct (M ^ m) (u₀ + t₀ • w₁)
    have hMz (m : ℕ) : z m = μ₀ ^ m • u₀ + (t₀ * μ₁ ^ m) • w₁ := by
      simp [z, matAct_add, matAct_smul, matAct_pow_of_eig heig, matAct_pow_of_eig hw₁, smul_smul]
    refine not_tendsto_of_orth_lower hx_ort (div_pos (mul_pos ht₀ (sq_pos_of_pos
      (norm_pos_iff.mpr hx_ne))) (by positivity : (0 : ℝ) < 1 + t₀ * ‖w₁‖)) htend
      (Eventually.of_forall fun m ↦ ?_)
    have hxz : ⟪x, z m⟫ = t₀ * μ₁ ^ m * ‖x‖ ^ 2 := by
      rw [hMz, inner_add_right, inner_smul_right, inner_smul_right, hx_ort, hxw]; ring
    have hμ₁_ne : μ₁ ≠ 0 := fun h ↦ by simp [h] at hμ₁_ge; linarith
    have hzp : 0 < ‖z m‖ := norm_pos_iff.mpr (fun h0 ↦ by
      rw [h0, inner_zero_right] at hxz
      exact mul_ne_zero (mul_ne_zero ht₀.ne' (pow_ne_zero m hμ₁_ne))
        (sq_pos_of_pos (norm_pos_iff.mpr hx_ne)).ne' hxz.symm)
    have hnum : ‖z m‖ ≤ |μ₁| ^ m * (1 + t₀ * ‖w₁‖) := by
      have hn : ‖z m‖ ≤ μ₀ ^ m + t₀ * |μ₁| ^ m * ‖w₁‖ := hMz m ▸ (norm_add_le _ _).trans
        (by simp [norm_smul, abs_of_pos hμ₀, abs_of_pos ht₀, hnorm, mul_assoc])
      nlinarith [pow_le_pow_left₀ hμ₀.le hμ₁_ge m]
    change _ ≤ |⟪x, ‖z m‖⁻¹ • z m⟫|
    rw [inner_smul_right, hxz, abs_mul, abs_of_pos (inv_pos.mpr hzp), abs_mul, abs_mul,
      abs_of_pos ht₀, abs_pow, abs_of_nonneg (sq_nonneg ‖x‖),
      div_le_iff₀ (by positivity : (0 : ℝ) < 1 + t₀ * ‖w₁‖)]
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ t₀ * ‖x‖ ^ 2)) (inv_pos.mpr hzp).le
    rw [← mul_assoc, inv_mul_cancel₀ hzp.ne', one_mul] at h2
    linarith [show ‖z m‖⁻¹ * (|μ₁| ^ m * (1 + t₀ * ‖w₁‖) * (t₀ * ‖x‖ ^ 2)) =
      ‖z m‖⁻¹ * (t₀ * |μ₁| ^ m * ‖x‖ ^ 2) * (1 + t₀ * ‖w₁‖) by ring]
  by_cases hμ : μ₁ = μ₀
  · rcases hμ with rfl; set N := M - μ₁ • 1
    have hNu₀ : matAct N u₀ = 0 := by simp [N, matAct_sub_left, matAct_smul_left, heig]
    by_cases h2e : ∃ w₁ : Vec3, w₁ ≠ 0 ∧ ⟪u₀, w₁⟫ = 0 ∧ matAct N w₁ = 0
    · rcases h2e with ⟨w₁, hw_ne, huw, hNw⟩
      exact hcontra_eig (sub_eq_zero.mp (by rwa [matAct_sub_left, matAct_smul_left, matAct_one]
        at hNw)) (by simpa [huw] using hw_ne)
    · have hker (v : Vec3) (hv : matAct N v = 0) : v = ⟪u₀, v⟫ • u₀ := by_contra fun hne ↦
        h2e ⟨v - ⟪u₀, v⟫ • u₀, sub_ne_zero.mpr hne, by simp [inner_sub_right, inner_smul_right,
          hnorm], by simp [matAct_sub, matAct_smul, hv, hNu₀]⟩
      obtain ⟨v, hN2v, hNv⟩ : ∃ v : Vec3, matAct (N * N) v = 0 ∧ matAct N v ≠ 0 := by
        by_contra hno; push Not at hno
        have hch : N * N * (M - μ₂ • 1) = 0 := by
          have hm := Matrix.aeval_self_charpoly M; rw [hcp, map_mul, map_mul] at hm
          simpa [N, Matrix.mul_assoc, Algebra.algebraMap_eq_smul_one] using hm
        set T := M - μ₂ • 1; have hT (v : Vec3) : matAct T v = ⟪u₀, matAct T v⟫ • u₀ :=
          hker _ (hno _ (by rw [← matAct_mul, hch, matAct_zero_left]))
        have hTij (i : Fin 3) : T i i = (u₀ 0 * T 0 i + u₀ 1 * T 1 i + u₀ 2 * T 2 i) * u₀ i := by
          have hi := congrArg (· i) (hT (WithLp.toLp 2 (Pi.single i 1)))
          fin_cases i <;> simpa [matAct_def, Matrix.mulVec, dotProduct, inner_eq_sum,
            Fin.sum_univ_three, Pi.single_apply] using hi
        have hTu : matAct T u₀ = (μ₁ - μ₂) • u₀ := by simp [T, matAct_sub_left, matAct_smul_left,
          heig, sub_smul]
        have hTtr : T.trace = μ₁ - μ₂ := by
          have h1 : T.trace = ⟪u₀, matAct T u₀⟫ := by
            rw [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, Matrix.diag_apply,
              Matrix.diag_apply, hTij 0, hTij 1, hTij 2, inner_eq_sum, matAct_apply_zero,
              matAct_apply_one, matAct_apply_two]; ring
          rw [h1, hTu, inner_smul_right, real_inner_self_eq_norm_sq, hnorm]; simp
        have hcp' : M.charpoly = (X - C μ₁) * (X ^ 2 + C (-(μ₁ + μ₂)) * X + C (μ₁ * μ₂)) := by
          rw [hcp]; simp only [map_neg, map_add, map_mul]; ring
        have hTtr2 : T.trace = M.trace - 3 * μ₂ := by simp [T, Matrix.trace_sub,
          Matrix.trace_smul, Matrix.trace_one, mul_comm]
        rcases (by linarith [trace_of_charpoly_factor hcp'] : μ₂ = μ₁) with rfl
        have hN0 (v : Vec3) : matAct N v = 0 := hno v (by
          rw [matAct_mul]; exact hno _ (by rw [← matAct_mul, hch, matAct_zero_left]))
        obtain ⟨e, he_ne, hue⟩ : ∃ e : Vec3, e ≠ 0 ∧ ⟪u₀, e⟫ = 0 := by
          by_cases h0 : u₀ 0 = 0 ∧ u₀ 1 = 0
          · exact ⟨vec3Mk 1 0 0, by simp, by rw [inner_eq_sum]; simp [h0.1]⟩
          · exact ⟨vec3Mk (-u₀ 1) (u₀ 0) 0, fun hz ↦ h0 ⟨by simpa using congrArg (· 1) hz,
              by linarith [show -u₀ 1 = 0 by simpa using congrArg (· 0) hz]⟩,
              by rw [inner_eq_sum]; simp; ring⟩
        exact he_ne (by simpa [hue] using hker e (hN0 e))
      have hNvx : matAct N v = ⟪u₀, matAct N v⟫ • u₀ := hker _ (by rwa [← matAct_mul])
      set α₀ := ⟪u₀, matAct N v⟫; have hα₀ : α₀ ≠ 0 := fun h0 ↦ hNv (by rw [hNvx, h0, zero_smul])
      set w₁ := (-α₀⁻¹) • (v - ⟪u₀, v⟫ • u₀); have hw₁_u : ⟪w₁, u₀⟫ = 0 := by
        rw [real_inner_comm]; simp [w₁, inner_smul_right, inner_sub_right, hnorm]
      have hw₁_s : matAct M w₁ = μ₁ • w₁ - u₀ := by
        have hNw₁ : matAct N w₁ = -u₀ := by simp [w₁, matAct_smul, matAct_sub, hNu₀, hNvx,
          smul_smul, inv_mul_cancel₀ hα₀]
        rw [matAct_sub_left, matAct_smul_left, matAct_one] at hNw₁; ext i
        have hi := congrArg (· i) hNw₁
        simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢; linarith
      have hw₁_m (m : ℕ) : matAct (M ^ m) w₁ = μ₁ ^ m • w₁ - ((m : ℝ) * μ₁ ^ (m - 1)) • u₀ :=
        Nat.rec (by simp) (fun m ih ↦ by
          rw [pow_succ', matAct_mul, ih, matAct_sub, matAct_smul, hw₁_s, matAct_smul, heig]
          cases m with | zero => simp | succ k =>
            simp only [Nat.add_sub_cancel, smul_sub, smul_smul, pow_succ]
            ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring) m
      obtain ⟨t₀, ht₀, htend⟩ := hlin w₁
      have ht_u : Tendsto (fun m ↦ ⟪‖matAct (M ^ m) (u₀ + t₀ • w₁)‖⁻¹ • matAct (M ^ m) (u₀ + t₀ •
          w₁), u₀⟫) atTop (nhds 1) := by
        simpa [real_inner_self_eq_norm_sq, hnorm] using
          htend.inner (𝕜 := ℝ) (tendsto_const_nhds (x := u₀))
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (μ₁ / t₀ + 1); have hle0 : (1 : ℝ) ≤ 0 := le_of_tendsto
        ht_u (eventually_atTop.mpr ⟨N₀, fun m hm ↦ by
        have hNm : (N₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; have hm1 : 1 ≤ m := by
          exact_mod_cast (by linarith [div_pos hμ₀ ht₀] : (1 : ℝ) ≤ N₀).trans hNm
        have hlin' : ⟪matAct (M ^ m) (u₀ + t₀ • w₁), u₀⟫ ≤ 0 := by
          rw [matAct_add, matAct_pow_of_eig heig, matAct_smul, hw₁_m, inner_add_left,
            inner_smul_left, inner_smul_left, inner_sub_left, inner_smul_left, hw₁_u,
            inner_smul_left, real_inner_self_eq_norm_sq, hnorm]
          simp only [one_pow, mul_one, mul_zero, zero_sub, RCLike.conj_to_real]
          have hpow : μ₁ ^ m = μ₁ * μ₁ ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
          rw [hpow]; have := (div_lt_iff₀ ht₀).mp (by linarith : μ₁ / t₀ < (m : ℝ))
          nlinarith [pow_pos hμ₀ (m - 1)]
        rw [inner_smul_left]; simp only [RCLike.conj_to_real]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hlin'⟩)
      linarith
  · obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (by rw [← Matrix.eval_charpoly, hcp]; simp : (Matrix.scalar (Fin 3) μ₁ - M).det = 0)
    set w₁ : Vec3 := WithLp.toLp 2 v; have hw₁ : matAct M w₁ = μ₁ • w₁ := by
      have h0 : matAct (Matrix.scalar (Fin 3) μ₁ - M) w₁ = 0 := by ext i; exact congrFun hv0 i
      rw [matAct_sub_left, sub_eq_zero] at h0
      ext i; simpa [matAct_def, Matrix.scalar_apply] using (congrArg (· i) h0).symm
    refine hcontra_eig hw₁ fun h0 ↦ hv_ne ?_; have h1 : w₁ = ⟪u₀, w₁⟫ • u₀ := sub_eq_zero.mp h0
    have h2 : (μ₁ - μ₀) • w₁ = 0 := by
      rw [sub_smul, ← hw₁, h1, matAct_smul, heig, smul_smul, smul_smul, mul_comm]; exact sub_self _
    ext i; exact congrArg (· i) ((smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hμ))

/-- **Necessity for 3D projective-linear local stability**: if $u_0$ is locally asymptotically
stable for $w \neq []$ ($0 < r$), then $u_0 \in \mathrm{branchCone}(r, w_0)$ and $M = P_w$ fixes
$u_0$ with positive eigenvalue $\mu_0 = \|M u_0\| > 0$ strictly dominating the other two roots. -/
theorem IsLocallyStableWordPoint.dominant_eigenvalue {r : ℝ} {w : List BranchSymbol} {u₀ : Vec3}
    (hr : 0 < r) (hw : w ≠ []) (hstab : IsLocallyStableWordPoint r w u₀) : u₀ ∈ posBilliardDomainX
    ∧ ‖u₀‖ = 1 ∧ orientVec u₀ = u₀ ∧ u₀ ∈ branchCone r (w[0]'(List.length_pos_iff.mpr hw)) ∧
    FollowsWord r w u₀ ∧ 0 < ‖matAct (wordMatrix r w) u₀‖ ∧ matAct (wordMatrix r w) u₀ = ‖matAct
    (wordMatrix r w) u₀‖ • u₀ ∧ ∃ p q : ℝ, (wordMatrix r w).charpoly = (X - C ‖matAct (wordMatrix r
    w) u₀‖) * (X ^ 2 + C p * X + C q) ∧ ∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → ‖z‖ < ‖matAct
    (wordMatrix r w) u₀‖ := by
  obtain ⟨hposX, hnorm, horient, hcone0, hfw, hμ₀, heig⟩ := hstab.1.properties hr hw
  set M := wordMatrix r w; set μ₀ := ‖matAct M u₀‖; have hroot : M.charpoly.eval μ₀ = 0 := by
    rw [Matrix.eval_charpoly]; by_contra hdet
    exact matAct_ne_zero_of_det_ne_zero hdet (by rw [← norm_pos_iff, hnorm]; exact zero_lt_one)
      (by rw [matAct_sub_left, heig]; ext i; simp [Matrix.scalar_apply])
  obtain ⟨p, q, hcp⟩ := charpoly_factor_of_isRoot hroot
  refine ⟨hposX, hnorm, horient, hcone0, hfw, hμ₀, heig, p, q, hcp, ?_⟩
  obtain ⟨r_fw, hr_fw, hbfw⟩ := Metric.isOpen_iff.mp (isOpen_followsWord r w) u₀ hfw
  obtain ⟨δ_L, hδ_L, hLyap⟩ := hstab.2.1 r_fw hr_fw; obtain ⟨δ_A, hδ_A, hAttr⟩ := hstab.2.2
  have hu_o := branchCone_subset_openQuadrantCone r _ hcone0
  have hlin (w₁ : Vec3) : ∃ t₀ : ℝ, 0 < t₀ ∧ Tendsto (fun m ↦ ‖matAct (M ^ m) (u₀ + t₀ • w₁)‖⁻¹ •
      matAct (M ^ m) (u₀ + t₀ • w₁)) atTop (nhds u₀) := by
    set g : ℝ → Vec3 := fun t ↦ u₀ + t • w₁
    have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    have hf : ContinuousAt (fun t : ℝ ↦ ‖g t‖⁻¹ • g t) 0 :=
      (hg.continuousAt.norm.inv₀ (by simp [g, hnorm])).smul hg.continuousAt
    have hdl : dist (‖g 0‖⁻¹ • g 0) u₀ < min δ_L δ_A := by simpa [g, hnorm] using lt_min hδ_L hδ_A
    have he1 := hg.continuousAt.norm.eventually (lt_mem_nhds (by simp [g, hnorm] : 0 < ‖g 0‖))
    have he2 := ((PiLp.continuous_apply 2 _ 0).continuousAt.comp hg.continuousAt).eventually
      (lt_mem_nhds (show 0 < g 0 0 by simpa [g] using hu_o.1))
    have he3 := ((PiLp.continuous_apply 2 _ 2).continuousAt.comp hg.continuousAt).eventually
      (gt_mem_nhds (show g 0 2 < 0 by simpa [g] using hu_o.2))
    have he4 := (hf.tendsto.dist tendsto_const_nhds).eventually (gt_mem_nhds hdl)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (((he1.and he2).and he3).and he4)
    set t₀ := δ / 2; have ht₀ : 0 < t₀ := half_pos hδ
    obtain ⟨⟨⟨hz_p, hz0⟩, hz2⟩, hvd⟩ := @hball t₀
      (by rw [Real.dist_eq, sub_zero, abs_of_pos ht₀]; dsimp [t₀]; linarith)
    set v := ‖g t₀‖⁻¹ • g t₀; have hvn : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hz_p.ne']
    have hvX : v ∈ billiardDomainX := (mem_billiardDomainX_iff v).mpr ⟨hvn, Or.inl
      ⟨(mul_pos (inv_pos.mpr hz_p) hz0).le, (mul_neg_of_pos_of_neg (inv_pos.mpr hz_p) hz2).le⟩⟩
    refine ⟨t₀, ht₀, ?_⟩
    have hiter (m : ℕ) : (sphericalBToB r)^[m * w.length] v = ‖matAct (M ^ m) (g t₀)‖⁻¹ •
        matAct (M ^ m) (g t₀) := by
      have hp : (piecewiseBToB r)^[m * w.length] v = matAct (M ^ m) v := Nat.rec (by simp)
        (fun m ih ↦ by
          have hsm := hLyap v hvX (lt_of_lt_of_le hvd (min_le_left _ _)) m
          rw [sphericalBToB_iterate_of_norm_eq_one r hvn, ih] at hsm
          have hne : matAct (M ^ m) v ≠ 0 := matAct_ne_zero_of_det_ne_zero
            (by rw [Matrix.det_pow]; exact pow_ne_zero m (det_wordMatrix_ne_zero hr.ne' w))
            (by rw [← norm_pos_iff, hvn]; exact zero_lt_one)
          have hfw_u := followsWord_smul_of_pos (norm_pos_iff.mpr hne) (hbfw hsm)
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul] at hfw_u
          rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih,
            piecewiseBToB_iterate_of_followsWord hfw_u, ← matAct_mul, pow_succ']) m
      rw [sphericalBToB_iterate_of_norm_eq_one r hvn, hp]; dsimp [v]
      rw [matAct_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_p), mul_inv,
        smul_smul]; congr 1; field_simp [hz_p.ne']
    simpa only [hiter] using hAttr v hvX (lt_of_lt_of_le hvd (min_le_right _ _))
  by_contra hnot; push Not at hnot; rcases hnot with ⟨z₀, hz₀, hz₀_ge⟩
  obtain ⟨z₁, z₂, hsum, hprod, hiff, hcplx, hreal⟩ := quad_complex_roots p q
  rcases lt_or_ge (p ^ 2 - 4 * q) 0 with hdisc | hdisc
  · obtain ⟨hn1, hn2⟩ := hcplx hdisc
    have : ‖z₀‖ ^ 2 = q := by rcases (hiff z₀).mp hz₀ with rfl | rfl <;> assumption
    exact lin_not_tendsto_of_complex hnorm hμ₀ heig hcp hdisc (by nlinarith [norm_nonneg z₀]) hlin
  · obtain ⟨r₁, r₂, rfl, rfl⟩ := hreal hdisc
    have hs : r₁ + r₂ = -p := by exact_mod_cast hsum
    have hp : r₁ * r₂ = q := by exact_mod_cast hprod
    have hf : X ^ 2 + C p * X + C q = (X - C r₁) * (X - C r₂) := by
      rw [show p = -(r₁ + r₂) by linarith, ← hp]; simp only [map_neg, map_add, map_mul]; ring
    rcases (hiff z₀).mp hz₀ with rfl | rfl
    · exact lin_not_tendsto_of_real hnorm hμ₀ heig (hf ▸ hcp)
        (by simpa [Complex.norm_real] using hz₀_ge) hlin
    · exact lin_not_tendsto_of_real hnorm hμ₀ heig (by rw [hf, mul_comm (X - C r₁)] at hcp; exact
        hcp) (by simpa [Complex.norm_real] using hz₀_ge) hlin

/-- **Palindromic necessity**: any locally stable periodic point $u_0$ for `w ++ w.map .swap13` ($w
\neq []$, $0 < r$) is a negative eigenvector of $J P_w$ strictly dominating the other roots. -/
theorem IsLocallyStableWordPoint.palindromic_neg_dominant_eig {r : ℝ} {w : List BranchSymbol} {u₀ :
    Vec3} (hr : 0 < r) (hw : w ≠ []) (hstab : IsLocallyStableWordPoint r (w ++ w.map
    BranchSymbol.swap13) u₀) : u₀ ∈ branchCone r (w[0]'(List.length_pos_iff.mpr hw)) ∧ FollowsWord
    r w u₀ ∧ ∃ lam₀ p q : ℝ, lam₀ < 0 ∧ matAct (revMatrixJ * wordMatrix r w) u₀ = lam₀ • u₀ ∧
    (revMatrixJ * wordMatrix r w).charpoly = (X - C lam₀) * (X ^ 2 + C p * X + C q) ∧ ∀ z : ℂ, z ^
    2 + (p : ℂ) * z + (q : ℂ) = 0 → ‖z‖ < -lam₀ := by
  obtain ⟨_, _, _, _, hfw2, hμ₀, heig2, P, Q, hcp2, hdom2⟩ := hstab.dominant_eigenvalue hr
    (List.append_ne_nil_of_left_ne_nil hw _)
  set M := revMatrixJ * wordMatrix r w; set μ₀ := ‖matAct (M ^ 2) u₀‖
  rw [wordMatrix_append_map_swap13] at hμ₀ heig2 hcp2 hdom2; change 0 < μ₀ at hμ₀; change
    matAct (M ^ 2) u₀ = μ₀ • u₀ at heig2; change (M ^ 2).charpoly = (X - C μ₀) * (X ^ 2 + C P *
    X + C Q) at hcp2; change ∀ z : ℂ, z ^ 2 + (P : ℂ) * z + (Q : ℂ) = 0 → ‖z‖ < μ₀ at hdom2
  obtain ⟨hfw1, hfw_h⟩ := (followsWord_append_iff r w (w.map BranchSymbol.swap13) u₀).mp hfw2
  have hcone0 := hfw1 0 (List.length_pos_iff.mpr hw); set s := Real.sqrt μ₀
  have hs_sq : s ^ 2 = μ₀ := Real.sq_sqrt hμ₀.le
  have hprod : M.charpoly.eval s * M.charpoly.eval (-s) = 0 := by
    have h := eval_charpoly_sq M s; rw [hs_sq, hcp2] at h
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at h
    linarith
  obtain ⟨lam₀, hlam_sq, hroot⟩ : ∃ lam₀ : ℝ, lam₀ ^ 2 = μ₀ ∧ M.charpoly.eval lam₀ = 0 :=
    (mul_eq_zero.mp hprod).elim (fun h ↦ ⟨s, hs_sq, h⟩) (fun h ↦ ⟨-s, by simp [hs_sq], h⟩)
  obtain ⟨p, q, hcp⟩ := charpoly_factor_of_isRoot hroot
  have hPQ : X ^ 2 + C P * X + C Q = X ^ 2 + C (2 * q - p ^ 2) * X + C (q ^ 2) := mul_left_cancel₀
    (monic_X_sub_C μ₀).ne_zero (by have h := charpoly_sq_of_charpoly hcp; rwa [hlam_sq, hcp2] at h)
  have hdom : ∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → ‖z‖ < |lam₀| := fun z hz ↦ by
    have hz2 : (z ^ 2) ^ 2 + ((2 * q - p ^ 2 : ℝ) : ℂ) * z ^ 2 + ((q ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination (z ^ 2 - (p : ℂ) * z + (q : ℂ)) * hz
    have hev := congrArg (eval₂ (algebraMap ℝ ℂ) (z ^ 2)) hPQ
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, Complex.coe_algebraMap] at hev
    have hlt := hdom2 (z ^ 2) (by rw [hev]; exact hz2)
    rw [norm_pow, ← hlam_sq, ← sq_abs lam₀] at hlt; nlinarith [norm_nonneg z, abs_nonneg lam₀]
  have hneg_ne : M.charpoly.eval (-lam₀) ≠ 0 := fun h0 ↦ by
    rw [hcp] at h0
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add, eval_pow, mul_eq_zero,
      sub_eq_zero] at h0
    have hlam_ne : lam₀ ≠ 0 := fun h ↦ by simp [h] at hlam_sq; linarith
    have hq0' : ((-lam₀ : ℝ) : ℂ) ^ 2 + (p : ℂ) * ((-lam₀ : ℝ) : ℂ) + (q : ℂ) = 0 := by
      exact_mod_cast h0.resolve_left fun h ↦ hlam_ne (by linarith)
    have := hdom (-lam₀ : ℝ) hq0'; simp [Complex.norm_real] at this
  have heig : matAct M u₀ = lam₀ • u₀ := eig_of_sq_eig hlam_sq heig2 hneg_ne
  have hlam_neg : lam₀ < 0 := by
    have hh_c : (piecewiseBToB r)^[w.length] u₀ ∈ branchCone r (w[0]'(List.length_pos_iff.mpr
        hw)).swap13 := by have h := hfw_h 0 (by simp [List.length_pos_iff.mpr hw]); rwa [
      List.getElem_map] at h
    have h0_p := (branchCone_subset_openQuadrantCone r _ hh_c).1
    rw [piecewiseBToB_iterate_of_followsWord hfw1, show matAct (wordMatrix r w) u₀ = matAct
      revMatrixJ (matAct M u₀) by dsimp [M]; rw [← matAct_mul, ← Matrix.mul_assoc,
      revMatrixJ_mul_self, Matrix.one_mul], heig, matAct_smul, show (lam₀ • matAct revMatrixJ
      u₀) 0 = lam₀ * u₀ 2 by simp [revMatrixJ_def]] at h0_p
    nlinarith [show u₀ 2 < 0 by simpa using (branchCone_subset_openQuadrantCone r _ hcone0).2]
  exact ⟨hcone0, hfw1, lam₀, p, q, hlam_neg, heig, hcp,
    fun z hz ↦ by simpa [abs_of_neg hlam_neg] using hdom z hz⟩

end
end Papers.arxiv_2512_24812
