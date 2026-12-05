module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Martínez-Finkelshtein, Rafael
   Morales, Daniel Perales, "Zeros of orthogonal little 𝑞-Jacobi polynomials: Interlacing and
   monotonicity", arXiv:2506.05492, https://arxiv.org/abs/2506.05492, DOI:
   https://doi.org/10.1090/proc/17603. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05492.LittleQJacobiZeros
public import Papers.arxiv_2506_05492.QLaguerreZeros

/-!
# Counterexamples Documenting Source Statement Discrepancies

Compiling counterexamples on genuine carriers (all denominators nonzero, all standing hypotheses
satisfied) for the statement discrepancies documented in `Papers/arxiv-2506.05492/README.md`
(`## Formalization Notes`, `arXiv:2506.05492v1`,
`little_q-jacobi.tex`):

1. **Remark 2.3 (`rem:interlacing.partial.order`)**: `erratum_remark_2_3_counterexample`.
2. **Lemma 2.5(1) (`lemma:limit` / `limitlmesh`)**: `erratum_lemma_2_5_1_counterexample`.
3. **Eq. (16) (`def:qbessel`) and Eq. (59) (`eq:qbessellemsh4`)**:
   `erratum_eq_16_qBessel_arg_counterexample`, `erratum_eq_59_qBessel_qDiffEq_counterexample`.
4. **Corollary 3.3 (`cor:interlacinglittleqJacobi`) parts (i) and (ii)**:
   `erratum_cor_3_3_i_counterexample`, `erratum_cor_3_3_ii_counterexample`.
5. **Proposition 3.4 (`littleqjacobimultiplicity`) and Table 1 Row 2 (`tab:2Q1`)**:
   `erratum_prop_3_4_open_interval_counterexample`, `erratum_table_1_row_2_counterexample`.
6. **Eq. (33) (`littleqjacobireciprocal2`)**:
   `erratum_eq_33_phi20_prefactor_counterexample`.
7. **Section 3.2.1 Eqs. (34)--(35)**:
   `erratum_eq_34_phi11_pos_root_counterexample`,
   `erratum_eq_34_35_phi11_nonreal_counterexample`.
8. **Section 3.2.2 Eqs. (38)--(39) (`2phi1interlacing1`, `2phi1interlacing2`)**:
   `erratum_eq_38_counterexample`, `erratum_eq_39_counterexample`.
9. **Lemma 4.1 (`Jordaaninterlacing`, degree-$n$ case)**:
   `erratum_lemma_4_1_deg_eq_counterexample`.
-/

@[expose] public section

open scoped Polynomial Topology

namespace Papers.arxiv_2506_05492

section ErrataCounterexamples

private lemma not_strictInterlaces_self_of_pos_deg {p : ℝ[X]} (hp : 1 ≤ p.natDegree) :
    ¬ StrictInterlaces p p := by
  intro h
  have hlen : (sortedRootsAsc p).length = p.natDegree :=
    length_sortedRootsAsc_of_splits h.splits_left
  exact lt_irrefl _ (h.2.2.2.2.2.1 0 (by omega) (by omega))

private lemma monic_quad_props {a b : ℝ} (hab : a ≤ b) :
    let f : ℝ[X] := (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)
    IsMonicRealRootedDeg 2 f ∧ sortedRootsAsc f = [a, b] := by
  set f : ℝ[X] := (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)
  have hf_m : f.Monic := (Polynomial.monic_X_sub_C a).mul (Polynomial.monic_X_sub_C b)
  have hf_sp : f.Splits := (Polynomial.Splits.X_sub_C a).mul (Polynomial.Splits.X_sub_C b)
  have hf_deg : f.natDegree = 2 := by
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero b),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hf_roots : f.roots = ({a, b} : Multiset ℝ) := by
    rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a)
      (Polynomial.X_sub_C_ne_zero b)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  refine ⟨⟨hf_m, hf_sp, hf_deg⟩, sortedRootsAsc_eq_of_pairwise_le (by simp [hab]) ?_⟩
  rw [hf_roots]; rfl

/-- Counterexample for Remark 2.3 (`rem:interlacing.partial.order`): the distinct monic quadratics
$p(x) = (x - 1)(x - 3)$ and $r(x) = (x - 1)(x - 7/2)$ share the common strict interlacer
$s(x) = (x - 2)(x - 4)$ and satisfy $p \ll r$, yet fail strict interlacing $p \prec r$ because
$\lambda_1(p) = 1 = \lambda_1(r)$. -/
theorem erratum_remark_2_3_counterexample :
    let p : ℝ[X] := (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (3 : ℝ))
    let r : ℝ[X] := (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (7 / 2 : ℝ))
    let s : ℝ[X] := (Polynomial.X - Polynomial.C (2 : ℝ)) * (Polynomial.X - Polynomial.C (4 : ℝ))
    IsMonicRealRootedDeg 2 p ∧ IsMonicRealRootedDeg 2 r ∧ IsMonicRealRootedDeg 2 s ∧
      p ≠ r ∧ StrictInterlaces p s ∧ StrictInterlaces r s ∧ RootLe p r ∧
      ¬ StrictInterlaces p r := by
  have hp_eq : (Polynomial.X - 1 : ℝ[X]) * (Polynomial.X - Polynomial.C (3 : ℝ)) =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (3 : ℝ)) := by simp
  have hr_eq : (Polynomial.X - 1 : ℝ[X]) * (Polynomial.X - Polynomial.C (7 / 2 : ℝ)) =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (7 / 2 : ℝ)) := by simp
  obtain ⟨hp_m, hp_s⟩ := monic_quad_props (a := (1 : ℝ)) (b := 3) (by norm_num)
  obtain ⟨hr_m, hr_s⟩ := monic_quad_props (a := (1 : ℝ)) (b := 7 / 2) (by norm_num)
  obtain ⟨hs_m, hs_s⟩ := monic_quad_props (a := (2 : ℝ)) (b := 4) (by norm_num)
  rw [← hp_eq] at hp_m hp_s
  rw [← hr_eq] at hr_m hr_s
  refine ⟨hp_m, hr_m, hs_m, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hev := congrArg (Polynomial.eval (3 : ℝ)) h
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_C] at hev
    norm_num at hev
  · refine ⟨hp_m.1.ne_zero, hs_m.1.ne_zero, hp_m.2.1, hs_m.2.1,
      Or.inl (by rw [hp_m.2.2, hs_m.2.2]), fun k hkp hks ↦ ?_, fun k hks hkp ↦ ?_⟩
    · simp only [hp_s, hs_s] at hkp hks ⊢
      rcases k with _ | _ | k
      · norm_num
      · norm_num
      · simp at hkp
    · simp only [hp_s, hs_s] at hkp hks ⊢
      rcases k with _ | k
      · norm_num
      · simp at hkp
  · refine ⟨hr_m.1.ne_zero, hs_m.1.ne_zero, hr_m.2.1, hs_m.2.1,
      Or.inl (by rw [hr_m.2.2, hs_m.2.2]), fun k hkr hks ↦ ?_, fun k hks hkr ↦ ?_⟩
    · simp only [hr_s, hs_s] at hkr hks ⊢
      rcases k with _ | _ | k
      · norm_num
      · norm_num
      · simp at hkr
    · simp only [hr_s, hs_s] at hkr hks ⊢
      rcases k with _ | k
      · norm_num
      · simp at hkr
  · refine ⟨hp_m.1.ne_zero, hr_m.1.ne_zero, hp_m.2.1, hr_m.2.1,
      by rw [hp_m.2.2, hr_m.2.2], fun k hkp hkr ↦ ?_⟩
    simp only [hp_s, hr_s] at hkp hkr ⊢
    rcases k with _ | _ | k
    · norm_num
    · norm_num
    · simp at hkp
  · intro h
    have h0 := h.2.2.2.2.2.1 0 (by rw [hp_s]; simp) (by rw [hr_s]; simp)
    simp only [hp_s, hr_s, List.getElem_cons_zero, lt_self_iff_false] at h0

/-- Counterexample for Lemma 2.5(1) (`lemma:limit` / `limitlmesh`): for $q = 1/2$ and $n = 2$,
the monic polynomials $u_k(x) = (x - \frac{1}{k + 3})(x - 1)$ belong to
$\mathbb{P}_2^*(\mathbb{R}) \cap \mathbb{P}_2^{1/2}(\mathbb{R}_{>0})$ for every $k \in \mathbb{N}$
and converge pointwise to $p(x) = x(x - 1) \in \mathbb{P}_2^*(\mathbb{R})$, yet $p$ has root
$0 \notin \mathbb{R}_{>0}$ and therefore $p \notin \overline{\mathbb{P}_2^{1/2}}(\mathbb{R}_{>0})$.
-/
theorem erratum_lemma_2_5_1_counterexample :
    let u : ℕ → ℝ[X] := fun k ↦
      (Polynomial.X - Polynomial.C (1 / ((k : ℝ) + 3))) * (Polynomial.X - 1)
    let p : ℝ[X] := Polynomial.X * (Polynomial.X - 1)
    (∀ k, IsMonicRealRootedDeg 2 (u k) ∧ InLogMeshClass (1 / 2) (Set.Ioi 0) 2 (u k)) ∧
      IsMonicRealRootedDeg 2 p ∧
      (∀ x : ℝ, Filter.Tendsto (fun k ↦ (u k).eval x) Filter.atTop (𝓝 (p.eval x))) ∧
      ¬ InClosedLogMeshClass (1 / 2) (Set.Ioi 0) 2 p := by
  have hp_eq : (Polynomial.X : ℝ[X]) * (Polynomial.X - 1) =
      (Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C (1 : ℝ)) := by simp
  obtain ⟨hp_m, _⟩ := monic_quad_props (a := (0 : ℝ)) (b := 1) (by norm_num)
  rw [← hp_eq] at hp_m
  refine ⟨fun k ↦ ?_, hp_m, fun x ↦ ?_, fun h ↦ ?_⟩
  · have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 3) := div_pos zero_lt_one (by positivity)
    have hk_lt : 1 / ((k : ℝ) + 3) < (1 / 2 : ℝ) * 1 := by
      rw [mul_one, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hu_eq : (Polynomial.X - Polynomial.C (1 / ((k : ℝ) + 3))) * (Polynomial.X - 1) =
        (Polynomial.X - Polynomial.C (1 / ((k : ℝ) + 3))) *
          (Polynomial.X - Polynomial.C (1 : ℝ)) := by simp
    obtain ⟨hu_m, hu_s⟩ := monic_quad_props (a := 1 / ((k : ℝ) + 3)) (b := 1) (by linarith)
    rw [← hu_eq] at hu_m hu_s
    refine ⟨hu_m, (inLogMeshClass_Ioi_iff_pairwise (by norm_num) Set.Subset.rfl).mpr ⟨?_, ?_⟩⟩
    · refine ⟨hu_m.1.ne_zero, hu_m.2.1, hu_m.2.2, fun r hr ↦ ?_⟩
      have hr' : r = 1 / ((k : ℝ) + 3) ∨ r = 1 := by
        have hm := mem_sortedRootsAsc.mpr hr
        rw [hu_s] at hm; simpa using hm
      rcases hr' with rfl | rfl
      · exact hk_pos
      · exact zero_lt_one
    · intro j hj
      simp only [hu_s, List.length_cons, List.length_nil] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [hu_s, List.getElem_cons_zero, List.getElem_cons_succ]
      exact hk_lt
  · have h3 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 3)) Filter.atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 2)
      refine h1.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      congr 1; push_cast; ring
    have hlim : Filter.Tendsto (fun k : ℕ ↦ (x - 1 / ((k : ℝ) + 3)) * (x - 1))
        Filter.atTop (𝓝 ((x - 0) * (x - 1))) :=
      (tendsto_const_nhds.sub h3).mul_const (x - 1)
    simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one] using hlim
  · have h0mem : (0 : ℝ) ∈ (Polynomial.X * (Polynomial.X - 1) : ℝ[X]).roots :=
      (Polynomial.mem_roots h.1.ne_zero).mpr (by simp)
    exact lt_irrefl (0 : ℝ) (h.1.root_mem h0mem)

/-- Counterexample for Eq. (16) (`def:qbessel`): at $n = 1, q = 1/2, b = -1, x = 1$, the actual
$a \to 0^+$ limit `QCalculus.qBesselPoly 1 (-1) (1/2)` evaluates to $-1/2$, whereas
${}_2\phi_1(q^{-1}, b q; 0; q, x)$ (omitting the factor $q$ in the argument) evaluates to $-2$. -/
theorem erratum_eq_16_qBessel_arg_counterexample :
    (QCalculus.qBesselPoly 1 (-1 : ℝ) (1 / 2)).eval 1 ≠
      (QCalculus.phi21Poly 1 ((-1 : ℝ) * (1 / 2)) 0 (1 / 2)).eval 1 := by
  rw [QCalculus.qBesselPoly_one (by norm_num) (by norm_num)]
  have hdeg : (QCalculus.phi21Poly 1 ((-1 : ℝ) * (1 / 2)) 0 (1 / 2)).natDegree ≤ 1 := by
    rw [QCalculus.phi21Poly_def]; exact QCalculus.natDegree_qHypergeomPoly_le 1 _ _ _
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [QCalculus.coeff_phi21Poly, Nat.zero_le, le_refl, ↓reduceIte,
    TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, pow_zero, pow_one]
  norm_num

/-- Counterexample for Eq. (59) (`eq:qbessellemsh4`): at $n = 1, q = 1/2, b = -1, x = 1$, the
printed $q$-difference equation with $+b x B(q x)$ and $c = -q^{-n}(1 - q^n)(1 + b q^n) + b - 1$
fails on `QCalculus.qBesselPoly 1 (-1) (1/2)`. -/
theorem erratum_eq_59_qBessel_qDiffEq_counterexample :
    let q : ℝ := 1 / 2
    let b : ℝ := -1
    let c : ℝ := -q⁻¹ * (1 - q) * (1 + b * q) + b - 1
    let B := QCalculus.qBesselPoly 1 b q
    (c * 1 + 1) * B.eval 1 ≠ b * 1 * B.eval (q * 1) + (1 - 1) * B.eval (q⁻¹ * 1) := by
  dsimp only
  rw [QCalculus.qBesselPoly_one (by norm_num) (by norm_num)]
  norm_num

/-- Counterexample for Corollary 3.3(i) (`cor:interlacinglittleqJacobi`): at $n = 1, q = 1/2,
a = 1, b = 0, t_1 = 1/2, t_2 = 1$, all stated hypotheses ($0 < a q < 1$, $0 \le q b < 1$,
$q^2 \le t_1, t_2 \le 1$, $t_1 t_2 \ne 1$) hold, yet both polynomials equal
$p_1(x; 1, 0 \mid 1/2)$ and fail strict interlacing. -/
theorem erratum_cor_3_3_i_counterexample :
    let q : ℝ := 1 / 2
    let a : ℝ := 1
    let b : ℝ := 0
    let t₁ : ℝ := 1 / 2
    let t₂ : ℝ := 1
    (0 < q ∧ q < 1 ∧ 0 < a * q ∧ a * q < 1 ∧ 0 ≤ q * b ∧ q * b < 1 ∧
      q ^ 2 ≤ t₁ ∧ t₁ ≤ 1 ∧ q ^ 2 ≤ t₂ ∧ t₂ ≤ 1 ∧ t₁ * t₂ ≠ 1) ∧
    ¬ StrictInterlaces (QCalculus.littleQJacobiPoly 1 a (t₁ * b) q)
        (QCalculus.littleQJacobiPoly 1 (t₂ * a) b q) := by
  refine ⟨by norm_num, ?_⟩
  simp only [mul_zero, one_mul]
  refine not_strictInterlaces_self_of_pos_deg ?_
  rw [QCalculus.natDegree_littleQJacobiPoly_real (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]

/-- Counterexample for Corollary 3.3(ii) (`cor:interlacinglittleqJacobi`): at $n = 1, q = 1/2,
a = 1, b = -1, t_1 = 1, t_2 = 1/2$, all stated hypotheses ($0 < a q < 1$, $b < 0$,
$q^2 \le t_1, t_2 \le 1$, $t_1 t_2 \ne 1$) hold, yet both polynomials equal
$p_1(x; 1, -1 \mid 1/2)$ and fail strict interlacing. -/
theorem erratum_cor_3_3_ii_counterexample :
    let q : ℝ := 1 / 2
    let a : ℝ := 1
    let b : ℝ := -1
    let t₁ : ℝ := 1
    let t₂ : ℝ := 1 / 2
    (0 < q ∧ q < 1 ∧ 0 < a * q ∧ a * q < 1 ∧ b < 0 ∧
      q ^ 2 ≤ t₁ ∧ t₁ ≤ 1 ∧ q ^ 2 ≤ t₂ ∧ t₂ ≤ 1 ∧ t₁ * t₂ ≠ 1) ∧
    ¬ StrictInterlaces (QCalculus.littleQJacobiPoly 1 a b q)
        (QCalculus.littleQJacobiPoly 1 a (t₁ * b) q) := by
  refine ⟨by norm_num, ?_⟩
  simp only [one_mul]
  refine not_strictInterlaces_self_of_pos_deg ?_
  rw [QCalculus.natDegree_littleQJacobiPoly_real (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]

/-- Counterexample for Proposition 3.4 (`littleqjacobimultiplicity`): at $n = 1, k = 1, q = 1/2,
a = 1$, $p_1(x; 1, q^{-1} \mid 1/2) = 1 - x$ has root $x = 1 \notin (0, 1)$, so it does not lie in
$\overline{\mathbb{P}_1^q}((0, 1))$. -/
theorem erratum_prop_3_4_open_interval_counterexample :
    let p := QCalculus.littleQJacobiPoly 1 (1 : ℝ) ((1 / 2 : ℝ) ^ (-(1 : ℤ))) (1 / 2)
    p.eval 1 = 0 ∧ ¬ InClosedLogMeshClass (1 / 2) (Set.Ioo 0 1) 1 p := by
  have hp : QCalculus.littleQJacobiPoly 1 (1 : ℝ) ((1 / 2 : ℝ) ^ (-(1 : ℤ))) (1 / 2) =
      1 - Polynomial.X := by
    ext k
    rcases k with _ | _ | k
    · simp [QCalculus.coeff_littleQJacobiPoly]
    · simp only [QCalculus.coeff_littleQJacobiPoly, le_refl, ↓reduceIte,
        Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
      norm_num
    · simp only [QCalculus.coeff_littleQJacobiPoly, show ¬ k + 1 + 1 ≤ 1 by omega, ↓reduceIte,
        Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
      simp
  refine ⟨by rw [hp]; simp, fun h ↦ ?_⟩
  have h1mem : (1 : ℝ) ∈ (QCalculus.littleQJacobiPoly 1 (1 : ℝ)
      ((1 / 2 : ℝ) ^ (-(1 : ℤ))) (1 / 2)).roots :=
    (Polynomial.mem_roots h.1.ne_zero).mpr (by rw [hp]; simp)
  exact lt_irrefl (1 : ℝ) (h.1.root_mem h1mem).2

/-- Counterexample for Table 1 Row 2 (`tab:2Q1`): at $n = 1, q = 1/2, b = 1/2, a = b = 1/2$,
${}_2\phi_1(q^{-1}, a; b; q, x) = 1 - 2 x$ has root $x = 1/2 = q \notin (0, q)$, so it does not
lie in $\overline{\mathbb{P}_1^q}((0, q))$. -/
theorem erratum_table_1_row_2_counterexample :
    let p := QCalculus.phi21Poly 1 (1 / 2 : ℝ) (1 / 2) (1 / 2)
    p.eval (1 / 2) = 0 ∧ ¬ InClosedLogMeshClass (1 / 2) (Set.Ioo 0 (1 / 2)) 1 p := by
  have hp : QCalculus.phi21Poly 1 (1 / 2 : ℝ) (1 / 2) (1 / 2) =
      1 - Polynomial.C 2 * Polynomial.X := by
    ext k
    rcases k with _ | _ | k
    · simp [QCalculus.coeff_phi21Poly]
    · simp only [QCalculus.coeff_phi21Poly, le_refl, ↓reduceIte,
        Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      norm_num
    · simp only [QCalculus.coeff_phi21Poly, show ¬ k + 1 + 1 ≤ 1 by omega, ↓reduceIte,
        Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      simp
  refine ⟨by rw [hp]; norm_num, fun h ↦ ?_⟩
  have hmem : (1 / 2 : ℝ) ∈ (QCalculus.phi21Poly 1 (1 / 2 : ℝ) (1 / 2) (1 / 2)).roots :=
    (Polynomial.mem_roots h.1.ne_zero).mpr (by rw [hp]; norm_num)
  exact lt_irrefl (1 / 2 : ℝ) (h.1.root_mem hmem).2

/-- Counterexample for Eq. (33) (`littleqjacobireciprocal2`): at $n = 2, q = 1/2, a = 3, x = 1/5$,
the printed prefactor $x^n / q^n$ yields $-19/100$, whereas the exact value of
${}_2\phi_0(q^{-2}, 3; -; 1/2, 1/5)$ is $-19/25$ (matching the exact prefactor $x^n / q^{n^2}$
in `QCalculus.eval_phi20Poly_eq_phi21Poly`). -/
theorem erratum_eq_33_phi20_prefactor_counterexample :
    let q : ℝ := 1 / 2
    let a : ℝ := 3
    let x : ℝ := 1 / 5
    (QCalculus.phi20Poly 2 a q).eval x ≠
      (x ^ 2 / q ^ 2) * TauCeti.qPochhammer a q 2 *
        (QCalculus.phi21Poly 2 0 (a⁻¹ * q ^ (1 - (2 : ℤ))) q).eval (q ^ 3 / (a * x)) := by
  dsimp only
  have hexact := QCalculus.eval_phi20Poly_eq_phi21Poly (K := ℝ) (q := 1 / 2) (a := 3) (n := 2)
    (x := 1 / 5) (by norm_num) (by norm_num)
    (by rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]; norm_num)
    (by rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]; norm_num)
    (by norm_num)
  rw [hexact]
  have hval : (QCalculus.phi21Poly 2 0 ((3 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (1 - (2 : ℤ))) (1 / 2)).eval
      ((1 / 2 : ℝ) ^ 3 / (3 * (1 / 5))) = -19 / 16 := by
    have hdeg : (QCalculus.phi21Poly 2 0 ((3 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (1 - (2 : ℤ)))
        (1 / 2)).natDegree ≤ 2 := by
      rw [QCalculus.phi21Poly_def]; exact QCalculus.natDegree_qHypergeomPoly_le 2 _ _ _
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    simp only [QCalculus.coeff_phi21Poly, Nat.zero_le, Nat.one_le_ofNat, le_refl, ↓reduceIte,
      TauCeti.qPochhammer_zero, TauCeti.qPochhammer_succ]
    norm_num
  have hpoch : TauCeti.qPochhammer (3 : ℝ) (1 / 2) 2 = 1 := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]; norm_num
  have hexp : ((1 / 2 : ℝ) ^ (1 - ((2 : ℕ) : ℤ))) = (1 / 2 : ℝ) ^ (1 - (2 : ℤ)) := rfl
  have hpow : (2 : ℕ) + 1 = 3 := rfl
  rw [hpoch, hpow, hexp, hval]
  norm_num

/-- Counterexample for Section 3.2.1 Eq. (34): at $n = 1, q = 1/2, b = 3 > 1$ (avoiding both
$b = 1$ and $b = q^{-1} = 2$), ${}_1\phi_1(q^{-1}; 3; 1/2, x) = 1 - x$ has positive root
$x = 1 \notin \mathbb{R}_{< 0}$. -/
theorem erratum_eq_34_phi11_pos_root_counterexample :
    let p := QCalculus.phi11Poly 1 (3 : ℝ) (1 / 2)
    p.eval 1 = 0 ∧ ¬ InLogMeshClass ((1 / 2) ^ 2) (Set.Iio 0) 1 p := by
  have hp : QCalculus.phi11Poly 1 (3 : ℝ) (1 / 2) = 1 - Polynomial.X := by
    ext k
    rcases k with _ | _ | k
    · simp [QCalculus.coeff_phi11Poly]
    · simp only [QCalculus.coeff_phi11Poly, le_refl, ↓reduceIte,
        Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
      norm_num
    · simp only [QCalculus.coeff_phi11Poly, show ¬ k + 1 + 1 ≤ 1 by omega, ↓reduceIte,
        Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
      simp
  refine ⟨by rw [hp]; norm_num, fun h ↦ ?_⟩
  have hmem : (1 : ℝ) ∈ (QCalculus.phi11Poly 1 (3 : ℝ) (1 / 2)).roots :=
    (Polynomial.mem_roots h.1.ne_zero).mpr (by rw [hp]; norm_num)
  have hlt : (1 : ℝ) < 0 := h.1.root_mem hmem
  linarith

/-- Counterexample for Section 3.2.1 Eqs. (34)--(35): at $n = 2, q = 1/2, b = 3 > 1$,
${}_1\phi_1(q^{-2}; 3; 1/2, x) = 4 x^2 - 3 x + 1$ has strictly positive values everywhere on `ℝ`,
so it does not split over `ℝ` (refuting both Eq. (34) and Eq. (35) for $b > 1$). -/
theorem erratum_eq_34_35_phi11_nonreal_counterexample :
    let p := QCalculus.phi11Poly 2 (3 : ℝ) (1 / 2)
    (∀ x : ℝ, 0 < p.eval x) ∧ ¬ p.Splits := by
  have hp : QCalculus.phi11Poly 2 (3 : ℝ) (1 / 2) =
      Polynomial.C 4 * Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1 := by
    ext k
    rcases k with _ | _ | _ | k
    · simp [QCalculus.coeff_phi11Poly]
    · simp only [QCalculus.coeff_phi11Poly, ↓reduceIte,
        Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      norm_num
    · simp only [QCalculus.coeff_phi11Poly, le_refl, ↓reduceIte, TauCeti.qPochhammer_succ,
        TauCeti.qPochhammer_zero, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      norm_num
    · simp only [QCalculus.coeff_phi11Poly, show ¬ k + 1 + 1 + 1 ≤ 2 by omega, ↓reduceIte,
        Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      simp
  have hpos : ∀ x : ℝ, 0 < (QCalculus.phi11Poly 2 (3 : ℝ) (1 / 2)).eval x := by
    intro x
    rw [hp]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    nlinarith [sq_nonneg (2 * x - 3 / 4)]
  refine ⟨hpos, fun hsp ↦ ?_⟩
  have hdeg : (QCalculus.phi11Poly 2 (3 : ℝ) (1 / 2)).natDegree = 2 := by
    rw [hp]
    have h1 : (Polynomial.C (4 : ℝ) * Polynomial.X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul (by norm_num : (4 : ℝ) ≠ 0), Polynomial.natDegree_X_pow]
    have h2 : (-Polynomial.C (3 : ℝ) * Polynomial.X + 1).natDegree < 2 := by
      calc
        (-Polynomial.C (3 : ℝ) * Polynomial.X + 1).natDegree
            ≤ max (-Polynomial.C (3 : ℝ) * Polynomial.X).natDegree (1 : ℝ[X]).natDegree :=
              Polynomial.natDegree_add_le _ _
        _ < 2 := by
          simp only [Polynomial.natDegree_one, max_lt_iff]
          refine ⟨?_, by omega⟩
          rw [neg_mul, Polynomial.natDegree_neg, Polynomial.natDegree_C_mul (by norm_num),
            Polynomial.natDegree_X]
          omega
    rw [show Polynomial.C (4 : ℝ) * Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1 =
        Polynomial.C (4 : ℝ) * Polynomial.X ^ 2 + (-Polynomial.C 3 * Polynomial.X + 1) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hcard : 0 < (QCalculus.phi11Poly 2 (3 : ℝ) (1 / 2)).roots.card := by
    rw [← hsp.natDegree_eq_card_roots, hdeg]; omega
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  have hne : QCalculus.phi11Poly 2 (3 : ℝ) (1 / 2) ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hzr : (QCalculus.phi11Poly 2 (3 : ℝ) (1 / 2)).eval r = 0 :=
    (Polynomial.mem_roots hne).mp hr
  linarith [hpos r]

/-- Counterexample for Section 3.2.2 Eq. (38) (`2phi1interlacing1`): at $n = 1, q = 1/2, b = 1/2,
a = 0, t_1 = 1/2, t_2 = 1$, all stated hypotheses ($0 < b < 1$, $0 \le a < b q^{n-1}$,
$q^2 \le t_1, t_2 \le 1$, $t_1 t_2 \ne 1$) hold, yet both polynomials coincide and fail strict
interlacing. -/
theorem erratum_eq_38_counterexample :
    let q : ℝ := 1 / 2
    let b : ℝ := 1 / 2
    let a : ℝ := 0
    let t₁ : ℝ := 1 / 2
    let t₂ : ℝ := 1
    (0 < q ∧ q < 1 ∧ 0 < b ∧ b < 1 ∧ 0 ≤ a ∧ a < b * q ^ (1 - 1) ∧
      q ^ 2 ≤ t₁ ∧ t₁ ≤ 1 ∧ q ^ 2 ≤ t₂ ∧ t₂ ≤ 1 ∧ t₁ * t₂ ≠ 1) ∧
    ¬ StrictInterlaces (QCalculus.phi21Poly 1 (t₁ * a) b q)
        (QCalculus.phi21Poly 1 (t₂ * a) (t₂ * b) q) := by
  refine ⟨by norm_num, ?_⟩
  simp only [mul_zero, one_mul]
  refine not_strictInterlaces_self_of_pos_deg ?_
  have hdeg : (QCalculus.phi21Poly 1 (0 : ℝ) (1 / 2) (1 / 2)).natDegree = 1 := by
    have hcomp : QCalculus.littleQJacobiPoly 1 (1 : ℝ) 0 (1 / 2) =
        (QCalculus.phi21Poly 1 (0 : ℝ) (1 / 2) (1 / 2)).comp
          (Polynomial.C (1 / 2 : ℝ) * Polynomial.X) := by
      simp [QCalculus.littleQJacobiPoly_def]
    have h1 := QCalculus.natDegree_littleQJacobiPoly_real (q := 1 / 2) (a := 1) (b := 0) (n := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [hcomp, Polynomial.natDegree_comp,
      Polynomial.natDegree_C_mul (by norm_num : (1 / 2 : ℝ) ≠ 0),
      Polynomial.natDegree_X, mul_one] at h1
    exact h1
  omega

/-- Counterexample for Section 3.2.2 Eq. (39) (`2phi1interlacing2`): at $n = 1, q = 1/2, b = 1/2,
a = -1, t_1 = 1, t_2 = 1/2$, all stated hypotheses ($0 < b < 1$, $a < 0$,
$q^2 \le t_1, t_2 \le 1$, $t_1 t_2 \ne 1$) hold, yet both polynomials coincide and fail strict
interlacing. -/
theorem erratum_eq_39_counterexample :
    let q : ℝ := 1 / 2
    let b : ℝ := 1 / 2
    let a : ℝ := -1
    let t₁ : ℝ := 1
    let t₂ : ℝ := 1 / 2
    (0 < q ∧ q < 1 ∧ 0 < b ∧ b < 1 ∧ a < 0 ∧
      q ^ 2 ≤ t₁ ∧ t₁ ≤ 1 ∧ q ^ 2 ≤ t₂ ∧ t₂ ≤ 1 ∧ t₁ * t₂ ≠ 1) ∧
    ¬ StrictInterlaces (QCalculus.phi21Poly 1 a b q)
        (QCalculus.phi21Poly 1 (t₁ * a) b q) := by
  refine ⟨by norm_num, ?_⟩
  simp only [one_mul]
  refine not_strictInterlaces_self_of_pos_deg ?_
  have hcomp : QCalculus.littleQJacobiPoly 1 (1 : ℝ) (-4) (1 / 2) =
      (QCalculus.phi21Poly 1 (-1 : ℝ) (1 / 2) (1 / 2)).comp
        (Polynomial.C (1 / 2 : ℝ) * Polynomial.X) := by
    simp only [QCalculus.littleQJacobiPoly_def]; norm_num
  have h1 := QCalculus.natDegree_littleQJacobiPoly_real (q := 1 / 2) (a := 1) (b := -4) (n := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hcomp, Polynomial.natDegree_comp,
    Polynomial.natDegree_C_mul (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Polynomial.natDegree_X, mul_one] at h1
  omega

/-- Counterexample for Lemma 4.1 (`Jordaaninterlacing`, degree-$n$ case): on $(-2, 2)$,
$p(x) = x^2 - 1$ ($\deg 2$) and $r(x) = x$ ($\deg 1$) satisfy $p \prec r$ with all roots in
$(-2, 2)$, and $A(x) = 1$, $B(x) = 5 - 2 x$ are strictly positive on $(-2, 2)$, yet
$g = A p + B r = -x^2 + 5 x - 1$ has degree $2$ and both roots strictly positive, so
$g \not\prec r$. -/
theorem erratum_lemma_4_1_deg_eq_counterexample :
    let p : ℝ[X] := Polynomial.X ^ 2 - 1
    let r : ℝ[X] := Polynomial.X
    let A : ℝ[X] := 1
    let B : ℝ[X] := Polynomial.C 5 - Polynomial.C 2 * Polynomial.X
    let g : ℝ[X] := A * p + B * r
    HasAllRootsIn (Set.Ioo (-2) 2) 2 p ∧
      HasAllRootsIn (Set.Ioo (-2) 2) 1 r ∧
      StrictInterlaces p r ∧
      HasConstStrictSignOn A (Set.Ioo (-2) 2) ∧
      HasConstStrictSignOn B (Set.Ioo (-2) 2) ∧
      g.natDegree = 2 ∧
      ¬ StrictInterlaces g r := by
  set p : ℝ[X] := Polynomial.X ^ 2 - 1
  set r : ℝ[X] := Polynomial.X
  set A : ℝ[X] := 1
  set B : ℝ[X] := Polynomial.C 5 - Polynomial.C 2 * Polynomial.X
  set g : ℝ[X] := A * p + B * r
  have hp_fac : p = (Polynomial.X - Polynomial.C (-1 : ℝ)) * (Polynomial.X - Polynomial.C 1) := by
    simp only [p, map_neg, map_one]; ring
  have hp_sp : p.Splits := by
    rw [hp_fac]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
  have hp_ne : p ≠ 0 := by
    rw [hp_fac]
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have hp_deg : p.natDegree = 2 := by
    rw [hp_fac, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _), Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hp_roots : p.roots = {(-1 : ℝ), 1} := by
    rw [hp_fac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hp_sort : sortedRootsAsc p = [(-1 : ℝ), 1] := by
    refine sortedRootsAsc_eq_of_pairwise_le (by norm_num) ?_
    rw [hp_roots]; rfl
  have hr_eq : r = Polynomial.X - Polynomial.C (0 : ℝ) := by simp [r]
  have hr_sp : r.Splits := by rw [hr_eq]; exact Polynomial.Splits.X_sub_C 0
  have hr_ne : r ≠ 0 := Polynomial.X_ne_zero
  have hr_deg : r.natDegree = 1 := Polynomial.natDegree_X
  have hr_roots : r.roots = {(0 : ℝ)} := by rw [hr_eq, Polynomial.roots_X_sub_C]
  have hr_sort : sortedRootsAsc r = [0] := by
    refine sortedRootsAsc_eq_of_pairwise_le (by simp) ?_
    rw [hr_roots]; rfl
  have hp_in : HasAllRootsIn (Set.Ioo (-2) 2) 2 p := by
    refine ⟨hp_ne, hp_sp, hp_deg, fun z hz ↦ ?_⟩
    have hz' : z = -1 ∨ z = 1 := by rw [hp_roots] at hz; simpa using hz
    rcases hz' with rfl | rfl <;> constructor <;> norm_num
  have hr_in : HasAllRootsIn (Set.Ioo (-2) 2) 1 r := by
    refine ⟨hr_ne, hr_sp, hr_deg, fun z hz ↦ ?_⟩
    rw [hr_roots, Multiset.mem_singleton] at hz
    subst hz; constructor <;> norm_num
  have hint : StrictInterlaces p r := by
    refine ⟨hp_ne, hr_ne, hp_sp, hr_sp, Or.inr (by omega), fun k hkp hkr ↦ ?_,
      fun k hkr hkp ↦ ?_⟩
    · simp only [hp_sort, hr_sort] at hkp hkr ⊢
      have hk : k = 0 := by simp at hkr; omega
      subst hk; norm_num
    · simp only [hp_sort, hr_sort] at hkp hkr ⊢
      have hk : k = 0 := by simp at hkr; omega
      subst hk; norm_num
  have hA : HasConstStrictSignOn A (Set.Ioo (-2) 2) :=
    Or.inl fun _ _ ↦ by simp [A]
  have hB : HasConstStrictSignOn B (Set.Ioo (-2) 2) :=
    Or.inl fun x hx ↦ by
      simp only [B, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linarith [hx.2]
  have hg_eq : g = -(Polynomial.X ^ 2) + Polynomial.C 5 * Polynomial.X - 1 := by
    simp only [g, A, B, p, r, map_ofNat]; ring
  have hg_deg : g.natDegree = 2 := by
    rw [hg_eq]
    have h1 : (-(Polynomial.X : ℝ[X]) ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
    have h2 : (Polynomial.C (5 : ℝ) * Polynomial.X - 1).natDegree < 2 := by
      rw [sub_eq_add_neg]
      calc
        (Polynomial.C (5 : ℝ) * Polynomial.X + (-1 : ℝ[X])).natDegree
            ≤ max (Polynomial.C (5 : ℝ) * Polynomial.X).natDegree (-1 : ℝ[X]).natDegree :=
              Polynomial.natDegree_add_le _ _
        _ < 2 := by
          simp only [Polynomial.natDegree_neg, Polynomial.natDegree_one, max_lt_iff]
          refine ⟨?_, by omega⟩
          rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]; omega
    rw [show -(Polynomial.X : ℝ[X]) ^ 2 + Polynomial.C 5 * Polynomial.X - 1 =
        -(Polynomial.X ^ 2) + (Polynomial.C 5 * Polynomial.X - 1) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  refine ⟨hp_in, hr_in, hint, hA, hB, hg_deg, fun hgr ↦ ?_⟩
  have hlen_g : (sortedRootsAsc g).length = 2 := by
    rw [length_sortedRootsAsc_of_splits hgr.splits_left, hg_deg]
  have hlen_r : (sortedRootsAsc r).length = 1 := by rw [hr_sort]; rfl
  have hlt0 : (sortedRootsAsc g)[0]'(by rw [hlen_g]; omega) < 0 := by
    have h := hgr.2.2.2.2.2.1 0 (by rw [hlen_g]; omega) (by rw [hlen_r]; omega)
    simpa [hr_sort] using h
  set z₀ := (sortedRootsAsc g)[0]'(by rw [hlen_g]; omega)
  have hgz₀ : g.eval z₀ = 0 :=
    (Polynomial.mem_roots hgr.ne_zero_left).mp (mem_sortedRootsAsc.mp (List.getElem_mem _))
  rw [hg_eq] at hgz₀
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at hgz₀
  nlinarith [sq_nonneg z₀]

/-- Unconditional non-degenerate joint-hypothesis witness (`n = 2`, `q = 1/2`, `a = 1/2`, `b = -1`,
`t₁ = 1/2`, `t₂ = 1/2`) showing that all standing and theorem hypotheses across Sections 2--4
(`Theorem A`, `Theorem 3.1`, `Theorem 3.2`, `Corollary 3.3`, `Theorem 3.6`, and `q`-Laguerre
localization) hold simultaneously on nontrivial degree-`2` polynomials. -/
theorem standing_hypotheses_nondegenerate_witness :
    let q : ℝ := 1 / 2
    let a : ℝ := 1 / 2
    let b : ℝ := -1
    let t₁ : ℝ := 1 / 2
    let t₂ : ℝ := 1 / 2
    (0 < q ∧ q < 1 ∧ 0 < a ∧ a * q < 1 ∧ b * q < 1 ∧ b < 0 ∧
      q ^ 2 ≤ t₁ ∧ t₁ < 1 ∧ q ^ 2 ≤ t₂ ∧ t₂ < 1 ∧ t₁ * t₂ ≠ 1) ∧
    InLogMeshClass q (Set.Ioo 0 1) 2 (QCalculus.littleQJacobiPoly 2 a b q) ∧
    StrictInterlaces (QCalculus.littleQJacobiPoly 2 a b q)
      (QCalculus.littleQJacobiPoly 1 (q * a) (q * b) q) ∧
    StrictInterlaces (QCalculus.littleQJacobiPoly 2 a b q)
      (QCalculus.littleQJacobiPoly 2 a (t₁ * b) q) ∧
    InLogMeshClass q (Set.Ioo 0 1) 2 (QCalculus.qBesselPoly 2 b q) ∧
    InLogMeshClass (q ^ 2) (Set.Ioi 0) 2 (qLaguerrePoly 2 (1 / 2) q) := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · exact thm_3_2_inLogMeshClass (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 2
  · exact thm_3_2_i (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact cor_3_3_ii (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 2
  · exact thm_3_6_qBessel_inLogMeshClass (by norm_num) (by norm_num) (by norm_num) 2
  · exact qLaguerrePoly_inLogMeshClass_qSq (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 2

end ErrataCounterexamples

end Papers.arxiv_2506_05492
