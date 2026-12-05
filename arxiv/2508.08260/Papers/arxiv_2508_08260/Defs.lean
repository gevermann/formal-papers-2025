module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Alemayehu G. Negash, Meaza F.
   Bogale, "Common Fixed Points for Weakly Compatible Mappings via Bivariate Auxiliary
   Functions", arXiv:2508.08260, https://arxiv.org/abs/2508.08260. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.BivariateGauge
public import PaperLib.Topology.FixedPoint.SeqWeakCompatible

/-!
# Definitions, Contraction Operators, and Jungck Iteration Sequences (`arXiv:2508.08260`)

This module sets up the core definitions and reusable analytical primitives for
Babu, Negash, and Bogale (`arXiv:2508.08260`):

1. **Bivariate six-term contraction functionals** (`bivariateMaxTerm` and `sastryMaxTerm`): the
   six-argument maximum/minimum expressions appearing in Theorem 2.1 (Equation (2.1)) and
   Sastry–Krishna Murthy's theorem (Theorem 1.10).
2. **Monotonicity and sequential limit bounds** (`bivariateMaxTerm_le_diag_of_le`,
   `tendsto_bivariateMaxTerm_of_tendsto`, `tendsto_sastryMaxTerm_of_tendsto`): upper-bounding the
   six-term operator by $\psi(\delta, \delta)$ whenever core displacements are at most $\delta$,
   and passing to the limit along non-Cauchy subsequences with vanishing step sizes.
3. **Interlaced Jungck iteration sequences** (`exists_jungckIterSeq`): inductive construction of
   sequences $(x_n)_{n \ge 0}$ and $(y_n)_{n \ge 0}$ in $K$ satisfying
   $y_{2n} = T x_{2n} = A x_{2n+1}$ and $y_{2n+1} = S x_{2n+1} = B x_{2n+2}$ whenever
   $T(K) \subseteq A(K)$ and $S(K) \subseteq B(K)$.

## Main declarations

- `Papers.arxiv_2508_08260.bivariateMaxTerm`, `Papers.arxiv_2508_08260.sastryMaxTerm`.
- `Papers.arxiv_2508_08260.bivariateMaxTerm_le_diag_of_le`,
  `Papers.arxiv_2508_08260.tendsto_bivariateMaxTerm_of_tendsto`,
  `Papers.arxiv_2508_08260.tendsto_sastryMaxTerm_of_tendsto`.
- `Papers.arxiv_2508_08260.exists_jungckIterSeq`.

## Source correspondence

- `main.tex`, Theorem 1.10 (lines 172–182): `sastryMaxTerm`.
- `main.tex`, Theorem 2.1 and Equation (2.1)
  (lines 201–220): `bivariateMaxTerm`, `exists_jungckIterSeq`.
-/

namespace Papers.arxiv_2508_08260

@[expose] public section

open Filter Set
open scoped NNReal Topology

section ContractionTerms

/-- Six-term maximum/minimum bivariate control expression in Theorem 2.1 of
Babu, Negash, and Bogale (`arXiv:2508.08260`). -/
noncomputable def bivariateMaxTerm {X : Type*} [PseudoMetricSpace X]
    (ψ : ℝ≥0 × ℝ≥0 → ℝ≥0) (A B S T : X → X) (x y : X) : ℝ≥0 :=
  max (ψ (nndist (A x) (B y), nndist (A x) (S x)))
    (max (ψ (nndist (A x) (B y), nndist (B y) (T y)))
      (max (ψ (nndist (A x) (S x), nndist (B y) (T y)))
        (max (ψ (nndist (B y) (T y), nndist (A x) (S x)))
          (max (min (ψ (nndist (B y) (S x), nndist (A x) (S x)))
                    (ψ (nndist (A x) (T y), nndist (B y) (T y))))
               (min (ψ (nndist (B y) (S x), nndist (B y) (T y)))
                    (ψ (nndist (A x) (T y), nndist (A x) (S x))))))))

/-- Unfolding identity for `bivariateMaxTerm`. -/
theorem bivariateMaxTerm_def {X : Type*} [PseudoMetricSpace X]
    (ψ : ℝ≥0 × ℝ≥0 → ℝ≥0) (A B S T : X → X) (x y : X) :
    bivariateMaxTerm ψ A B S T x y =
      max (ψ (nndist (A x) (B y), nndist (A x) (S x)))
        (max (ψ (nndist (A x) (B y), nndist (B y) (T y)))
          (max (ψ (nndist (A x) (S x), nndist (B y) (T y)))
            (max (ψ (nndist (B y) (T y), nndist (A x) (S x)))
              (max (min (ψ (nndist (B y) (S x), nndist (A x) (S x)))
                        (ψ (nndist (A x) (T y), nndist (B y) (T y))))
                   (min (ψ (nndist (B y) (S x), nndist (B y) (T y)))
                        (ψ (nndist (A x) (T y), nndist (A x) (S x)))))))) := rfl

/-- Six-term maximum bivariate control expression in Sastry–Krishna Murthy's theorem. -/
noncomputable def sastryMaxTerm {X : Type*} [PseudoMetricSpace X]
    (ψ : ℝ≥0 × ℝ≥0 → ℝ≥0) (A T : X → X) (x y : X) : ℝ≥0 :=
  max (ψ (nndist (A x) (A y), nndist (T x) (A x)))
    (max (ψ (nndist (A x) (A y), nndist (T y) (A y)))
      (max (ψ (nndist (T x) (A x), nndist (T y) (A y)))
        (max (ψ (nndist (T y) (A y), nndist (T x) (A x)))
          (max (ψ (nndist (T x) (A y), nndist (T x) (A x)))
               (ψ (nndist (T x) (A y), nndist (T y) (A y)))))))

/-- Unfolding identity for `sastryMaxTerm`. -/
theorem sastryMaxTerm_def {X : Type*} [PseudoMetricSpace X]
    (ψ : ℝ≥0 × ℝ≥0 → ℝ≥0) (A T : X → X) (x y : X) :
    sastryMaxTerm ψ A T x y =
      max (ψ (nndist (A x) (A y), nndist (T x) (A x)))
        (max (ψ (nndist (A x) (A y), nndist (T y) (A y)))
          (max (ψ (nndist (T x) (A x), nndist (T y) (A y)))
            (max (ψ (nndist (T y) (A y), nndist (T x) (A x)))
              (max (ψ (nndist (T x) (A y), nndist (T x) (A x)))
                   (ψ (nndist (T x) (A y), nndist (T y) (A y))))))) := rfl

/-- Diagonal upper bound for `bivariateMaxTerm`: if `nndist (A x) (B y) ≤ δ`,
`nndist (A x) (S x) ≤ δ`, `nndist (B y) (T y) ≤ δ`, and at least one cross-distance
`nndist (B y) (S x)` or `nndist (A x) (T y)` is at most `δ`, then
`bivariateMaxTerm ψ A B S T x y ≤ ψ (δ, δ)`. -/
theorem bivariateMaxTerm_le_diag_of_le {X : Type*} [PseudoMetricSpace X]
    {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {A B S T : X → X} {x y : X} {δ : ℝ≥0}
    (hAB : nndist (A x) (B y) ≤ δ) (hAS : nndist (A x) (S x) ≤ δ)
    (hBT : nndist (B y) (T y) ≤ δ)
    (hcross : nndist (B y) (S x) ≤ δ ∨ nndist (A x) (T y) ≤ δ) :
    bivariateMaxTerm ψ A B S T x y ≤ ψ (δ, δ) := by
  rw [bivariateMaxTerm_def]
  refine max_le (hψ.monotone ⟨hAB, hAS⟩) (max_le (hψ.monotone ⟨hAB, hBT⟩)
    (max_le (hψ.monotone ⟨hAS, hBT⟩) (max_le (hψ.monotone ⟨hBT, hAS⟩) (max_le ?_ ?_))))
  · rcases hcross with hBS | hAT
    · exact (min_le_left _ _).trans (hψ.monotone ⟨hBS, hAS⟩)
    · exact (min_le_right _ _).trans (hψ.monotone ⟨hAT, hBT⟩)
  · rcases hcross with hBS | hAT
    · exact (min_le_left _ _).trans (hψ.monotone ⟨hBS, hBT⟩)
    · exact (min_le_right _ _).trans (hψ.monotone ⟨hAT, hAS⟩)

/-- Limit upper bound for `bivariateMaxTerm` along sequences whose pairwise distances converge to
`(ε, 0, 0, ε, ε)`: the limit of `bivariateMaxTerm` is bounded by `ψ (ε, ε)`. -/
theorem tendsto_bivariateMaxTerm_of_tendsto {X : Type*} [PseudoMetricSpace X]
    {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {A B S T : X → X} {u v : ℕ → X} {ε : ℝ≥0}
    (hAB : Tendsto (fun k ↦ nndist (A (u k)) (B (v k))) atTop (nhds ε))
    (hAS : Tendsto (fun k ↦ nndist (A (u k)) (S (u k))) atTop (nhds 0))
    (hBT : Tendsto (fun k ↦ nndist (B (v k)) (T (v k))) atTop (nhds 0))
    (hBS : Tendsto (fun k ↦ nndist (B (v k)) (S (u k))) atTop (nhds ε))
    (hAT : Tendsto (fun k ↦ nndist (A (u k)) (T (v k))) atTop (nhds ε)) :
    Tendsto (fun k ↦ bivariateMaxTerm ψ A B S T (u k) (v k)) atTop (nhds (ψ (ε, 0))) := by
  have hc := hψ.continuous
  have h1 := (hc.tendsto (ε, 0)).comp (hAB.prodMk_nhds hAS)
  have h2 := (hc.tendsto (ε, 0)).comp (hAB.prodMk_nhds hBT)
  have h3 := (hc.tendsto (0, 0)).comp (hAS.prodMk_nhds hBT)
  have h4 := (hc.tendsto (0, 0)).comp (hBT.prodMk_nhds hAS)
  have h5a := (hc.tendsto (ε, 0)).comp (hBS.prodMk_nhds hAS)
  have h5b := (hc.tendsto (ε, 0)).comp (hAT.prodMk_nhds hBT)
  have h6a := (hc.tendsto (ε, 0)).comp (hBS.prodMk_nhds hBT)
  have h6b := (hc.tendsto (ε, 0)).comp (hAT.prodMk_nhds hAS)
  have hall := h1.max (h2.max (h3.max (h4.max ((h5a.min h5b).max (h6a.min h6b)))))
  have h0_le : ψ (0, 0) ≤ ψ (ε, 0) := hψ.monotone ⟨zero_le, le_rfl⟩
  have heq :
      max (ψ (ε, 0)) (max (ψ (ε, 0)) (max (ψ (0, 0)) (max (ψ (0, 0))
        (max (min (ψ (ε, 0)) (ψ (ε, 0))) (min (ψ (ε, 0)) (ψ (ε, 0))))))) = ψ (ε, 0) := by
    simp only [min_self, max_self, max_eq_right h0_le]
  simpa only [bivariateMaxTerm_def, Function.comp_def, heq] using hall

/-- Limit bound for `sastryMaxTerm` along sequences with `nndist (A (u k)) (A (v k)) → ε`,
`nndist (T (u k)) (A (u k)) → 0`, `nndist (T (v k)) (A (v k)) → 0`, and
`nndist (T (u k)) (A (v k)) → ε`. -/
theorem tendsto_sastryMaxTerm_of_tendsto {X : Type*} [PseudoMetricSpace X]
    {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {A T : X → X} {u v : ℕ → X} {ε : ℝ≥0}
    (hAA : Tendsto (fun k ↦ nndist (A (u k)) (A (v k))) atTop (nhds ε))
    (hTA_u : Tendsto (fun k ↦ nndist (T (u k)) (A (u k))) atTop (nhds 0))
    (hTA_v : Tendsto (fun k ↦ nndist (T (v k)) (A (v k))) atTop (nhds 0))
    (hTA_uv : Tendsto (fun k ↦ nndist (T (u k)) (A (v k))) atTop (nhds ε)) :
    Tendsto (fun k ↦ sastryMaxTerm ψ A T (u k) (v k)) atTop (nhds (ψ (ε, 0))) := by
  have hc := hψ.continuous
  have h1 := (hc.tendsto (ε, 0)).comp (hAA.prodMk_nhds hTA_u)
  have h2 := (hc.tendsto (ε, 0)).comp (hAA.prodMk_nhds hTA_v)
  have h3 := (hc.tendsto (0, 0)).comp (hTA_u.prodMk_nhds hTA_v)
  have h4 := (hc.tendsto (0, 0)).comp (hTA_v.prodMk_nhds hTA_u)
  have h5 := (hc.tendsto (ε, 0)).comp (hTA_uv.prodMk_nhds hTA_u)
  have h6 := (hc.tendsto (ε, 0)).comp (hTA_uv.prodMk_nhds hTA_v)
  have hall := h1.max (h2.max (h3.max (h4.max (h5.max h6))))
  have h0_le : ψ (0, 0) ≤ ψ (ε, 0) := hψ.monotone ⟨zero_le, le_rfl⟩
  have heq :
      max (ψ (ε, 0)) (max (ψ (ε, 0)) (max (ψ (0, 0)) (max (ψ (0, 0))
        (max (ψ (ε, 0)) (ψ (ε, 0)))))) = ψ (ε, 0) := by
    simp only [max_self, max_eq_right h0_le]
  simpa only [sastryMaxTerm_def, Function.comp_def, heq] using hall

end ContractionTerms

section JungckIteration

/-- Inductive construction of the interlaced Jungck iteration sequences `(x_n)` and `(y_n)`
satisfying `x n ∈ K`, `y (2 * n) = T (x (2 * n)) = A (x (2 * n + 1))`, and
`y (2 * n + 1) = S (x (2 * n + 1)) = B (x (2 * n + 2))` whenever `T '' K ⊆ A '' K` and
`S '' K ⊆ B '' K`. -/
theorem exists_jungckIterSeq {X : Type*} {K : Set X} {A B S T : X → X}
    (hTK : T '' K ⊆ A '' K) (hSK : S '' K ⊆ B '' K) {x₀ : X} (hx₀ : x₀ ∈ K) :
    ∃ (x y : ℕ → X), x 0 = x₀ ∧ (∀ n, x n ∈ K) ∧
      (∀ n, y (2 * n) = T (x (2 * n))) ∧
      (∀ n, y (2 * n) = A (x (2 * n + 1))) ∧
      (∀ n, y (2 * n + 1) = S (x (2 * n + 1))) ∧
      (∀ n, y (2 * n + 1) = B (x (2 * n + 2))) := by
  classical
  have stepA : ∀ u ∈ K, ∃ v ∈ K, A v = T u := fun u hu ↦ hTK ⟨u, hu, rfl⟩
  have stepB : ∀ u ∈ K, ∃ v ∈ K, B v = S u := fun u hu ↦ hSK ⟨u, hu, rfl⟩
  let x : ℕ → X := Nat.rec x₀ fun n prev ↦
    if hn : Even n then
      if hp : prev ∈ K then (stepA prev hp).choose else prev
    else
      if hp : prev ∈ K then (stepB prev hp).choose else prev
  have hx0 : x 0 = x₀ := rfl
  have hx_mem : ∀ n, x n ∈ K := by
    intro n
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      change (if hn : Even n then
          if hp : x n ∈ K then (stepA (x n) hp).choose else x n
        else
          if hp : x n ∈ K then (stepB (x n) hp).choose else x n) ∈ K
      split_ifs with hn
      · exact (stepA (x n) ih).choose_spec.1
      · exact (stepB (x n) ih).choose_spec.1
  have hA_step : ∀ n, A (x (2 * n + 1)) = T (x (2 * n)) := by
    intro n
    have hev : Even (2 * n) := even_two_mul n
    change A (if hn : Even (2 * n) then
        if hp : x (2 * n) ∈ K then (stepA (x (2 * n)) hp).choose else x (2 * n)
      else
        if hp : x (2 * n) ∈ K then (stepB (x (2 * n)) hp).choose else x (2 * n)) =
      T (x (2 * n))
    simp only [hev, hx_mem, ↓reduceDIte]
    exact (stepA (x (2 * n)) (hx_mem (2 * n))).choose_spec.2
  have hB_step : ∀ n, B (x (2 * n + 2)) = S (x (2 * n + 1)) := by
    intro n
    have hodd : ¬ Even (2 * n + 1) := by simp
    change B (if hn : Even (2 * n + 1) then
        if hp : x (2 * n + 1) ∈ K then (stepA (x (2 * n + 1)) hp).choose else x (2 * n + 1)
      else
        if hp : x (2 * n + 1) ∈ K then (stepB (x (2 * n + 1)) hp).choose else x (2 * n + 1)) =
      S (x (2 * n + 1))
    simp only [hodd, hx_mem, ↓reduceDIte]
    exact (stepB (x (2 * n + 1)) (hx_mem (2 * n + 1))).choose_spec.2
  let y : ℕ → X := fun m ↦ if Even m then T (x m) else S (x m)
  have hy_even : ∀ n, y (2 * n) = T (x (2 * n)) := fun n ↦ by simp [y]
  have hy_odd : ∀ n, y (2 * n + 1) = S (x (2 * n + 1)) := fun n ↦ by simp [y]
  exact ⟨x, y, hx0, hx_mem, hy_even, fun n ↦ (hy_even n).trans (hA_step n).symm,
    hy_odd, fun n ↦ (hy_odd n).trans (hB_step n).symm⟩

end JungckIteration

end

end Papers.arxiv_2508_08260
