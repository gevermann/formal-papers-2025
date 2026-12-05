module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Yoshida, "Intrinsic Geometry of
   Operational Contexts: A Riemannian-Style Framework for Quantum Channels", arXiv:2512.12944
   (v1), https://arxiv.org/abs/2512.12944. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12944.SLayer
public import Papers.arxiv_2512_12944.NLayer

/-!
# Source Discrepancy Counterexamples: S-Layer & N-Layer (`arXiv:2512.12944v1`)

Constructs compiling counterexamples on genuine carriers satisfying all standing and local
assumptions of Kazuyuki Yoshida, *Intrinsic Geometry of Operational Contexts: A Riemannian-Style
Framework for Quantum Channels* (`arXiv:2512.12944v1`), proved under standard Lean axioms and
documenting the two geometric/variational discrepancies (#4 and #5) recorded in
`Papers/arxiv-2512.12944/README.md (`## Formalization Notes`)`:

1. **Section 4.2, lines 426–428 (quadratic Hessian for eq. (4.1), `\label{eq:quadratic-F}`)**:
   `erratum_sec4_2_quadratic_hessian_counterexample` constructs a 2-context coupled graph with
   positive weight `w_{01} = w_{10} = 1 > 0`, positive-definite internal stiffness `K_c = I_1`,
   and self-consistent configuration `qStar = 0`, proving that the intrinsic metric entry
   `g_{00}(0) = 2 ≠ 1 = (K_0)_{00}`. The exact Hessian includes the isotropic diagonal shift
   `δ_{ab} ∑_{C' ≠ C} w_{CC'}` (`intrinsicMetric_quadraticSelfPreservation` in `SLayer.lean`),
   reducing to `g_{ab}(C) = (K_C)_{ab}` only in the isolated case `w_{CC'} = 0`.

2. **Section 5.2, Definition 5.3 eq. (5.2) & Proposition 5.4 eqs. (5.3)–(5.4) (lines 552–581)**:
   `erratum_prop5_4_neighbor_coupling_counterexample` constructs a 2-context coupled graph with
   `w_{01} = w_{10} = 1 > 0` and smooth eq. (4.1)-style neighbour-dependent local functionals
   `F_0(q) = (1/2) (q(0) - 1)² + (1/2) (q(0) - q(1))²` and
   `F_1(q) = (1/2) q(1)² + (1/2) (q(1) - q(0))²`, proving that `qStar = (4/7, 3/7)` is a global
   stationary point of `globalActionGeneral G F` (`fderiv = 0`), while the literal Proposition 5.4
   left-hand side `∂_{q_0(0)} F_0(qStar) + (Δ qStar)_0(0)` equals `-1/7 ≠ 0`. The exact
   stationarity equation includes the cross-neighbour variation `∑_{v ≠ u} ∂_{q_a(u)} F_v(q)`
   (`fderiv_globalActionGeneral_eq_zero_iff_split` in `NLayer.lean`).
-/

public section

namespace Papers.arxiv_2512_12944

section GeometricDiscrepancies

/-- Two-context complete graph with unit symmetric ghost-coupling weights `w_{01} = w_{10} = 1`. -/
private def twoContextGraph : ContextGraph (Fin 2) where
  graph := ⊤
  weight u v := if u ≠ v then 1 else 0
  weight_symm := by
    intro u v
    by_cases h : u = v <;> simp [h, eq_comm]
  weight_nonneg := by
    intro u v
    split_ifs <;> norm_num
  weight_eq_zero_of_not_adj := by
    intro u v h
    simp only [SimpleGraph.top_adj, not_not] at h
    simp [h]

private lemma twoContextGraph_weight_zero_one : twoContextGraph.weight 0 1 = 1 := by
  simp [twoContextGraph]

private lemma twoContextGraph_weight_one_zero : twoContextGraph.weight 1 0 = 1 := by
  simp [twoContextGraph]

/-- **Counterexample to Section 4.2, lines 426–428 (`arXiv:2512.12944v1`)**:
for the quadratic self-preservation functional eq. (4.1) (`\label{eq:quadratic-F}`) on a
2-context graph with positive ghost coupling `w_{01} = 1 > 0`, positive-definite symmetric
stiffness `K_c = I_1`, preferred charges `qBar = 0`, and self-consistent configuration `qStar = 0`,
the intrinsic metric entry satisfies `g_{00}(0) = 2 ≠ 1 = (K_0)_{00}`. -/
theorem erratum_sec4_2_quadratic_hessian_counterexample :
    ∃ (G : ContextGraph (Fin 2)) (K : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (qBar qStar : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      0 < G.weight 0 1 ∧
      (∀ c : Fin 2, (K c).IsSymm ∧ (K c).PosDef) ∧
      IsSelfConsistentCharges (quadraticSelfPreservation G K qBar) qStar ∧
      intrinsicMetric
        (fun x : EuclideanSpace ℝ (Fin 1) ↦
          quadraticSelfPreservation G K qBar 0 (Function.update qStar 0 x))
        (qStar 0) 0 0 = 2 ∧
      K 0 0 0 = 1 ∧
      intrinsicMetric
        (fun x : EuclideanSpace ℝ (Fin 1) ↦
          quadraticSelfPreservation G K qBar 0 (Function.update qStar 0 x))
        (qStar 0) 0 0 ≠ K 0 0 0 := by
  refine ⟨twoContextGraph, fun _ ↦ 1, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [twoContextGraph_weight_zero_one]
    norm_num
  · intro _
    exact ⟨Matrix.isSymm_one, Matrix.PosDef.one⟩
  · rw [isSelfConsistentCharges_iff]
    intro c v
    have hzero :
        quadraticSelfPreservation twoContextGraph
          (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 c 0 = 0 := by
      simp [quadraticSelfPreservation_def]
    rw [hzero, quadraticSelfPreservation_def]
    have h1 :
        0 ≤ (1 / 2 : ℝ) *
          inner ℝ (Function.update (0 : Fin 2 → EuclideanSpace ℝ (Fin 1)) c v c - 0)
            (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)
              (Function.update (0 : Fin 2 → EuclideanSpace ℝ (Fin 1)) c v c - 0)) := by
      have hlin : Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) v = v := by
        ext i
        simp
      simp only [Function.update_self, sub_zero, hlin]
      exact mul_nonneg (by norm_num) real_inner_self_nonneg
    have h2 :
        0 ≤ (1 / 2 : ℝ) * ∑ c' : Fin 2,
          twoContextGraph.weight c c' *
            ‖Function.update (0 : Fin 2 → EuclideanSpace ℝ (Fin 1)) c v c -
              Function.update (0 : Fin 2 → EuclideanSpace ℝ (Fin 1)) c v c'‖ ^ 2 := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun c' _ ↦ ?_)
      exact mul_nonneg (twoContextGraph.weight_nonneg c c') (sq_nonneg _)
    exact add_nonneg h1 h2
  · rw [intrinsicMetric_quadraticSelfPreservation twoContextGraph (fun _ ↦ Matrix.isSymm_one)]
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    simp only [↓reduceIte, herase, Finset.sum_singleton, twoContextGraph_weight_zero_one,
      Matrix.one_apply_eq]
    norm_num
  · simp
  · rw [intrinsicMetric_quadraticSelfPreservation twoContextGraph (fun _ ↦ Matrix.isSymm_one)]
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    simp only [↓reduceIte, herase, Finset.sum_singleton, twoContextGraph_weight_zero_one,
      Matrix.one_apply_eq]
    norm_num

/-- Neighbour-dependent eq. (4.1)-style local functionals on `Fin 2`:
`F 0 q = (1/2) (q 0 0 - 1)² + (1/2) (q 0 0 - q 1 0)²`,
`F 1 q = (1/2) (q 1 0)² + (1/2) (q 1 0 - q 0 0)²`. -/
private noncomputable def coupledLocalF (u : Fin 2) (q : Fin 2 → (Fin 1 → ℝ)) : ℝ :=
  if u = 0 then
    (1 / 2 : ℝ) * (q 0 0 - 1) ^ 2 + (1 / 2 : ℝ) * (q 0 0 - q 1 0) ^ 2
  else
    (1 / 2 : ℝ) * (q 1 0) ^ 2 + (1 / 2 : ℝ) * (q 1 0 - q 0 0) ^ 2

/-- Stationary charge field `qStar 0 0 = 4/7`, `qStar 1 0 = 3/7` for `coupledLocalF` on
`twoContextGraph`. -/
private noncomputable def coupledQStar (u : Fin 2) (_ : Fin 1) : ℝ :=
  if u = 0 then (4 / 7 : ℝ) else (3 / 7 : ℝ)

private lemma hasFDerivAt_sq_sub_const (u : Fin 2) (c : ℝ) (q : Fin 2 → (Fin 1 → ℝ)) :
    HasFDerivAt (fun p : Fin 2 → (Fin 1 → ℝ) ↦ (1 / 2 : ℝ) * (p u 0 - c) ^ 2)
      ((q u 0 - c) • coordCLM u (0 : Fin 1)) q := by
  have h0 : HasFDerivAt (fun p : Fin 2 → (Fin 1 → ℝ) ↦ p u 0 - c)
      (coordCLM u (0 : Fin 1)) q := by
    have h := (coordCLM u (0 : Fin 1)).hasFDerivAt (x := q) |>.sub_const c
    convert h using 1
    ext p
    simp [coordCLM_apply]
  have hsq := (h0.mul h0).const_mul (1 / 2 : ℝ)
  convert hsq using 1
  · ext p
    simp [pow_two]
  · ext h
    simp [smul_eq_mul]
    ring

private lemma hasFDerivAt_sq_diff (u v : Fin 2) (q : Fin 2 → (Fin 1 → ℝ)) :
    HasFDerivAt (fun p : Fin 2 → (Fin 1 → ℝ) ↦ (1 / 2 : ℝ) * (p u 0 - p v 0) ^ 2)
      ((q u 0 - q v 0) • (coordCLM u (0 : Fin 1) - coordCLM v (0 : Fin 1))) q := by
  have h0 : HasFDerivAt (fun p : Fin 2 → (Fin 1 → ℝ) ↦ p u 0 - p v 0)
      (coordCLM u (0 : Fin 1) - coordCLM v (0 : Fin 1)) q := by
    have h := ((coordCLM u (0 : Fin 1)).hasFDerivAt (x := q)).sub
      ((coordCLM v (0 : Fin 1)).hasFDerivAt (x := q))
    convert h using 1
    ext p
    simp [coordCLM_apply]
  have hsq := (h0.mul h0).const_mul (1 / 2 : ℝ)
  convert hsq using 1
  · ext p
    simp [pow_two]
  · ext h
    simp [smul_eq_mul]
    ring

private lemma hasFDerivAt_coupledLocalF_zero (q : Fin 2 → (Fin 1 → ℝ)) :
    HasFDerivAt (coupledLocalF 0)
      ((q 0 0 - 1) • coordCLM 0 (0 : Fin 1) +
        (q 0 0 - q 1 0) • (coordCLM 0 (0 : Fin 1) - coordCLM 1 (0 : Fin 1))) q := by
  have hfun : coupledLocalF 0 =
      fun p : Fin 2 → (Fin 1 → ℝ) ↦
        (1 / 2 : ℝ) * (p 0 0 - 1) ^ 2 + (1 / 2 : ℝ) * (p 0 0 - p 1 0) ^ 2 := by
    ext p
    simp [coupledLocalF]
  rw [hfun]
  exact (hasFDerivAt_sq_sub_const 0 1 q).add (hasFDerivAt_sq_diff 0 1 q)

private lemma hasFDerivAt_coupledLocalF_one (q : Fin 2 → (Fin 1 → ℝ)) :
    HasFDerivAt (coupledLocalF 1)
      ((q 1 0 - 0) • coordCLM 1 (0 : Fin 1) +
        (q 1 0 - q 0 0) • (coordCLM 1 (0 : Fin 1) - coordCLM 0 (0 : Fin 1))) q := by
  have hfun : coupledLocalF 1 =
      fun p : Fin 2 → (Fin 1 → ℝ) ↦
        (1 / 2 : ℝ) * (p 1 0 - 0) ^ 2 + (1 / 2 : ℝ) * (p 1 0 - p 0 0) ^ 2 := by
    ext p
    simp [coupledLocalF]
  rw [hfun]
  exact (hasFDerivAt_sq_sub_const 1 0 q).add (hasFDerivAt_sq_diff 1 0 q)

/-- **Counterexample to literal Proposition 5.4, eqs. (5.3)–(5.4) (`arXiv:2512.12944v1`)**:
for neighbour-dependent local functionals `F_C(q(C); {q(C')}_{C' ~ C})` (Definition 5.3 eq. (5.2))
on a 2-context graph with positive ghost coupling `w_{01} = 1 > 0`, the charge field
`qStar = (4/7, 3/7)` is a global stationary point of `globalActionGeneral G F` (`fderiv = 0`), yet
the literal Proposition 5.4 left-hand side `∂_{q_0(0)} F_0(qStar) + (Δ qStar)_0(0)` equals
`-1/7 ≠ 0` because the cross-neighbour variation `∂_{q_0(0)} F_1(qStar) = 1/7` is omitted. -/
theorem erratum_prop5_4_neighbor_coupling_counterexample :
    ∃ (G : ContextGraph (Fin 2)) (F : Fin 2 → (Fin 2 → (Fin 1 → ℝ)) → ℝ)
      (qStar : Fin 2 → (Fin 1 → ℝ)),
      0 < G.weight 0 1 ∧
      (∀ u : Fin 2, DifferentiableAt ℝ (F u) qStar) ∧
      fderiv ℝ (globalActionGeneral G F) qStar = 0 ∧
      fderiv ℝ (fun v : Fin 1 → ℝ ↦ F 0 (Function.update qStar 0 v)) (qStar 0)
        (Pi.single 0 1) + contextLaplacian G qStar 0 0 = -(1 / 7 : ℝ) ∧
      fderiv ℝ (fun v : Fin 1 → ℝ ↦ F 0 (Function.update qStar 0 v)) (qStar 0)
        (Pi.single 0 1) + contextLaplacian G qStar 0 0 ≠ 0 := by
  have hF0 := hasFDerivAt_coupledLocalF_zero coupledQStar
  have hF1 := hasFDerivAt_coupledLocalF_one coupledQStar
  have hdiff : ∀ u : Fin 2, DifferentiableAt ℝ (coupledLocalF u) coupledQStar := by
    intro u
    fin_cases u
    · exact hF0.differentiableAt
    · exact hF1.differentiableAt
  have hq0 : coupledQStar 0 0 = 4 / 7 := by simp [coupledQStar]
  have hq1 : coupledQStar 1 0 = 3 / 7 := by simp [coupledQStar]
  have hlap0 : contextLaplacian twoContextGraph coupledQStar 0 0 = 1 / 7 := by
    simp only [contextLaplacian_apply, Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, ContextGraph.weight_self, twoContextGraph_weight_zero_one,
      hq0, hq1]
    norm_num
  have hlap1 : contextLaplacian twoContextGraph coupledQStar 1 0 = -(1 / 7 : ℝ) := by
    simp only [contextLaplacian_apply, Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, ContextGraph.weight_self, twoContextGraph_weight_one_zero,
      hq0, hq1]
    norm_num
  have hd00 : fderiv ℝ (coupledLocalF 0) coupledQStar (Pi.single 0 (Pi.single 0 1)) =
      -(2 / 7 : ℝ) := by
    rw [hF0.fderiv]
    simp [hq0, hq1]
    norm_num
  have hd10 : fderiv ℝ (coupledLocalF 1) coupledQStar (Pi.single 0 (Pi.single 0 1)) =
      (1 / 7 : ℝ) := by
    rw [hF1.fderiv]
    simp [hq0, hq1]
    norm_num
  have hd01 : fderiv ℝ (coupledLocalF 0) coupledQStar (Pi.single 1 (Pi.single 0 1)) =
      -(1 / 7 : ℝ) := by
    rw [hF0.fderiv]
    simp [hq0, hq1]
    norm_num
  have hd11 : fderiv ℝ (coupledLocalF 1) coupledQStar (Pi.single 1 (Pi.single 0 1)) =
      (2 / 7 : ℝ) := by
    rw [hF1.fderiv]
    simp [hq0, hq1]
    norm_num
  have hstat : fderiv ℝ (globalActionGeneral twoContextGraph coupledLocalF) coupledQStar = 0 := by
    rw [fderiv_globalActionGeneral_eq_zero_iff twoContextGraph hdiff]
    intro u a
    fin_cases a
    fin_cases u
    · simp only [Fin.zero_eta, Fin.sum_univ_two, hd00, hd10, hlap0]
      norm_num
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.sum_univ_two, hd01, hd11, hlap1]
      norm_num
  have hlhs :
      fderiv ℝ (fun v : Fin 1 → ℝ ↦ coupledLocalF 0 (Function.update coupledQStar 0 v))
          (coupledQStar 0) (Pi.single 0 1) + contextLaplacian twoContextGraph coupledQStar 0 0 =
        -(1 / 7 : ℝ) := by
    rw [fderiv_update_single (hdiff 0) 0, hd00, hlap0]
    norm_num
  refine ⟨twoContextGraph, coupledLocalF, coupledQStar, ?_, hdiff, hstat, hlhs, ?_⟩
  · rw [twoContextGraph_weight_zero_one]
    norm_num
  · rw [hlhs]
    norm_num

end GeometricDiscrepancies

end Papers.arxiv_2512_12944
