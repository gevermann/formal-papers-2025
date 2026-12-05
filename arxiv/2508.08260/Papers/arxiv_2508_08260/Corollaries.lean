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

public import Papers.arxiv_2508_08260.MainTheorem

/-!
# Corollaries and Power-Sum Specializations (`arXiv:2508.08260`, Corollaries 2.2–2.3, Theorem 2.5)

This module formalizes and proves the corollaries and specializations in Section 2 of Babu,
Negash, and Bogale (`arXiv:2508.08260`):

1. **Corollary 2.2 (`corollary_2_2`)**: linear contractive gauge $\varphi(t) = r t$ for
   $r \in [0, 1)$, handling both $r \in (0, 1)$ via `isContractiveGauge_const_mul` and the
   degenerate constant-map case $r = 0$.
2. **Corollary 2.3 (`corollary_2_3`, `corollary_2_3_literal`)**: two-mapping specialization
   ($S = T$, $B = A$) of Theorem 2.1, together with the literal variant replacing the second
   argument of the second term by $d(Ty, Ty)$.
3. **Theorem 2.5 (`theorem_2_5`)**: specialization to the weighted power-sum auxiliary function
   $\psi(a, b) = (a^p + r b^q)^\lambda$ under range inclusions $T(K) \subseteq A(K)$ and
   $S(K) \subseteq B(K)$ and completeness of any of $T(K)$, $S(K)$, $A(K)$, or $B(K)$.
4. **Remark 2.6 (`remark_2_6_banach`, `remark_2_6_boyd_wong`)**: classical specializations to
   Banach's contraction principle and upper semicontinuous Boyd–Wong control functions via
   `exists_contractiveGauge_of_upperSemicontinuous`.

## Main declarations

- `Papers.arxiv_2508_08260.corollary_2_2`.
- `Papers.arxiv_2508_08260.corollary_2_3`, `Papers.arxiv_2508_08260.corollary_2_3_literal`.
- `Papers.arxiv_2508_08260.theorem_2_5`.
- `Papers.arxiv_2508_08260.remark_2_6_banach`, `Papers.arxiv_2508_08260.remark_2_6_boyd_wong`.

## Source correspondence

- `main.tex`, Corollary 2.2 (lines 466–479): `corollary_2_2`.
- `main.tex`, Corollary 2.3 (lines 481–495): `corollary_2_3`,
  `corollary_2_3_literal`.
- `main.tex`, Theorem 2.5 (lines 501–517): `theorem_2_5`.
- `main.tex`, Remark 2.6 (lines 519–531):
  `remark_2_6_banach`, `remark_2_6_boyd_wong`.

## Formalization notes

- In `main.tex` lines 467 and 482, the contractive inequality is
  written for all $x, y \in X$ although $A, B, S, T$ are only assumed to be self-maps on $K$;
  both corollaries are proved under the sharper hypothesis $x, y \in K$.
- In `main.tex` line 485 (Corollary 2.3), the second term
  contains $d(Ty, Ty)$ in place of $d(Ay, Ty)$; `corollary_2_3` proves the direct specialization
  of Theorem 2.1 with $d(Ay, Ty)$, and `corollary_2_3_literal` deduces the literal statement.
- In `main.tex` line 510 (Theorem 2.5), the condition
  $r = 0 \lor q > 0$ is needed so that $(0^p + r \cdot 0^q)^\lambda = 0$ under $0^0 = 1$.
- In `remark_2_6_boyd_wong` (Remark 2.6(i)), the boundary hypothesis $\psi_0(0) = 0$ is required
  for continuous contractive-gauge majorization (Lemma 1.12).
-/

namespace Papers.arxiv_2508_08260

@[expose] public section

open Filter Set
open scoped NNReal Topology

section Corollaries

private lemma tendsto_of_cauchySeq_even {X : Type*} [MetricSpace X] {y : ℕ → X}
    (hcauchy : CauchySeq y) {z : X}
    (hz : Tendsto (fun n ↦ y (2 * n)) atTop (nhds z)) : Tendsto y atTop (nhds z) := by
  have heven : Tendsto (fun n ↦ 2 * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  rw [Metric.tendsto_atTop] at hz ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hcauchy (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hz (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (heven.eventually (eventually_ge_atTop N₁))
  let M := max K N₂
  refine ⟨N₁, fun n hn ↦ ?_⟩
  linarith [dist_triangle (y n) (y (2 * M)) z,
    hN₁ n hn (2 * M) (hK M (le_max_left K N₂)), hN₂ M (le_max_right K N₂)]

private lemma tendsto_of_cauchySeq_odd {X : Type*} [MetricSpace X] {y : ℕ → X}
    (hcauchy : CauchySeq y) {z : X}
    (hz : Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds z)) : Tendsto y atTop (nhds z) := by
  have hodd : Tendsto (fun n ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  rw [Metric.tendsto_atTop] at hz ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hcauchy (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hz (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hodd.eventually (eventually_ge_atTop N₁))
  let M := max K N₂
  refine ⟨N₁, fun n hn ↦ ?_⟩
  linarith [dist_triangle (y n) (y (2 * M + 1)) z,
    hN₁ n hn (2 * M + 1) (hK M (le_max_left K N₂)), hN₂ M (le_max_right K N₂)]

/-- **Corollary 2.2 (`arXiv:2508.08260`)**: linear contractive gauge
`φ(t) = r * t` (`0 ≤ r < 1`) specialization of Theorem 2.1. -/
theorem corollary_2_2 {X : Type*} [MetricSpace X] {K : Set X}
    (hKne : K.Nonempty) {A B S T : X → X}
    (hAK : MapsTo A K K) (hBK : MapsTo B K K) (hSK : MapsTo S K K) (hTK : MapsTo T K K)
    {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {r : ℝ≥0} (hr : r < 1)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K,
      ψ (nndist (S x) (T y), nndist (S x) (T y)) ≤ r * bivariateMaxTerm ψ A B S T x y)
    (hwAS : Function.WeaklyCompatible (hAK.restrict A K K) (hSK.restrict S K K))
    (hwBT : Function.WeaklyCompatible (hBK.restrict B K K) (hTK.restrict T K K))
    (hTA_sub : T '' K ⊆ A '' K) (hSB_cl : closure (S '' K) ⊆ B '' K)
    (hcomp : IsComplete (T '' K) ∨ IsComplete (closure (S '' K)) ∨
      IsComplete (A '' K) ∨ IsComplete (B '' K)) :
    ∃! z, z ∈ K ∧ A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  have hsolve : ∀ {r' : ℝ≥0}, 0 < r' → r' < 1 →
      (∀ x ∈ K, ∀ y ∈ K,
        ψ (nndist (S x) (T y), nndist (S x) (T y)) ≤ r' * bivariateMaxTerm ψ A B S T x y) →
      ∃! z, z ∈ K ∧ A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
    intro r' hr0 hr1 hcontr'
    have hSB_sub : S '' K ⊆ B '' K := subset_closure.trans hSB_cl
    refine existsUnique_commonFixedPt_of_lim hKne hAK hBK hSK hTK hψ
      (isContractiveGauge_const_mul hr0 hr1) hcontr' hwAS hwBT hTA_sub hSB_sub
      fun {y} hy_even hy_odd hcauchy ↦ ?_
    have heven_m : StrictMono (fun n ↦ 2 * n) := fun a b (hab : a < b) ↦ by dsimp only; omega
    have hodd_m : StrictMono (fun n ↦ 2 * n + 1) := fun a b (hab : a < b) ↦ by dsimp only; omega
    rcases hcomp with hTc | hSc | hAc | hBc
    · obtain ⟨z, hzT, hz_lim⟩ := cauchySeq_tendsto_of_isComplete hTc hy_even
        (hcauchy.comp_tendsto heven_m.tendsto_atTop)
      exact ⟨z, tendsto_of_cauchySeq_even hcauchy hz_lim, Or.inl (hTA_sub hzT)⟩
    · obtain ⟨z, hzS, hz_lim⟩ := cauchySeq_tendsto_of_isComplete hSc
        (fun n ↦ subset_closure (hy_odd n)) (hcauchy.comp_tendsto hodd_m.tendsto_atTop)
      exact ⟨z, tendsto_of_cauchySeq_odd hcauchy hz_lim, Or.inr (hSB_cl hzS)⟩
    · obtain ⟨z, hzA, hz_lim⟩ := cauchySeq_tendsto_of_isComplete hAc
        (fun n ↦ hTA_sub (hy_even n)) (hcauchy.comp_tendsto heven_m.tendsto_atTop)
      exact ⟨z, tendsto_of_cauchySeq_even hcauchy hz_lim, Or.inl hzA⟩
    · obtain ⟨z, hzB, hz_lim⟩ := cauchySeq_tendsto_of_isComplete hBc
        (fun n ↦ hSB_sub (hy_odd n)) (hcauchy.comp_tendsto hodd_m.tendsto_atTop)
      exact ⟨z, tendsto_of_cauchySeq_odd hcauchy hz_lim, Or.inr hzB⟩
  by_cases hr0 : 0 < r
  · exact hsolve hr0 hr hcontr
  · have hr_eq : r = 0 := le_antisymm (not_lt.mp hr0) zero_le
    refine hsolve (r' := 1 / 2) (by norm_num) (by norm_num) fun x hx y hy ↦ ?_
    have h0 := hcontr x hx y hy
    rw [hr_eq, zero_mul, nonpos_iff_eq_zero] at h0
    rw [h0]
    exact zero_le

/-- **Corollary 2.3 (`arXiv:2508.08260`)**: two-mapping specialization
(`S = T`, `B = A`) of Theorem 2.1. -/
theorem corollary_2_3 {X : Type*} [MetricSpace X] {K : Set X}
    (hKne : K.Nonempty) {A T : X → X}
    (hAK : MapsTo A K K) (hTK : MapsTo T K K)
    {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsContractiveGauge φ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K,
      ψ (nndist (T x) (T y), nndist (T x) (T y)) ≤ φ (bivariateMaxTerm ψ A A T T x y))
    (hwAT : Function.WeaklyCompatible (hAK.restrict A K K) (hTK.restrict T K K))
    (hTA_cl : closure (T '' K) ⊆ A '' K)
    (hcomp : IsComplete (T '' K) ∨ IsComplete (A '' K)) :
    ∃! z, z ∈ K ∧ A z = z ∧ T z = z := by
  have hcomp' : IsComplete (closure (T '' K)) ∨ IsComplete (closure (T '' K)) ∨
      IsComplete (A '' K) ∨ IsComplete (A '' K) := by
    rcases hcomp with hTc | hAc
    · exact Or.inl (by rwa [hTc.isClosed.closure_eq])
    · exact Or.inr (Or.inr (Or.inl hAc))
  obtain ⟨z, ⟨hzK, hAz, _, _, hTz⟩, huniq⟩ :=
    main_theorem hKne hAK hAK hTK hTK hψ hφ hcontr hwAT hwAT hTA_cl hTA_cl hcomp'
  exact ⟨z, ⟨hzK, hAz, hTz⟩, fun w ⟨hwK, hAw, hTw⟩ ↦ huniq w ⟨hwK, hAw, hAw, hTw, hTw⟩⟩

/-- Literal second-term variant of Corollary 2.3 (`main.tex`,
line 485) where `d(Ay, Ty)` in the second argument of the second term is replaced by `d(Ty, Ty)`.
-/
theorem corollary_2_3_literal {X : Type*} [MetricSpace X] {K : Set X}
    (hKne : K.Nonempty) {A T : X → X}
    (hAK : MapsTo A K K) (hTK : MapsTo T K K)
    {ψ : ℝ≥0 × ℝ≥0 → ℝ≥0} (hψ : IsBivariateAuxiliary ψ)
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsContractiveGauge φ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K,
      ψ (nndist (T x) (T y), nndist (T x) (T y)) ≤
        φ (max (ψ (nndist (A x) (A y), nndist (A x) (T x)))
          (max (ψ (nndist (A x) (A y), nndist (T y) (T y)))
            (max (ψ (nndist (A x) (T x), nndist (A y) (T y)))
              (max (ψ (nndist (A y) (T y), nndist (A x) (T x)))
                (max (min (ψ (nndist (A y) (T x), nndist (A x) (T x)))
                          (ψ (nndist (A x) (T y), nndist (A y) (T y))))
                     (min (ψ (nndist (A y) (T x), nndist (A y) (T y)))
                          (ψ (nndist (A x) (T y), nndist (A x) (T x))))))))))
    (hwAT : Function.WeaklyCompatible (hAK.restrict A K K) (hTK.restrict T K K))
    (hTA_cl : closure (T '' K) ⊆ A '' K)
    (hcomp : IsComplete (T '' K) ∨ IsComplete (A '' K)) :
    ∃! z, z ∈ K ∧ A z = z ∧ T z = z := by
  refine corollary_2_3 hKne hAK hTK hψ hφ (fun x hx y hy ↦ (hcontr x hx y hy).trans ?_)
    hwAT hTA_cl hcomp
  rw [bivariateMaxTerm_def]
  refine hφ.monotone
    (max_le (le_max_left _ _) (max_le ?_ ((le_max_right _ _).trans (le_max_right _ _))))
  have hmono : ψ (nndist (A x) (A y), nndist (T y) (T y)) ≤
      ψ (nndist (A x) (A y), nndist (A y) (T y)) := by
    rw [nndist_self]
    exact hψ.monotone_right _ zero_le
  exact hmono.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- **Theorem 2.5 (`arXiv:2508.08260`)**: common fixed-point theorem for the
weighted power-sum bivariate auxiliary function $\psi(a, b) = (a^p + r b^q)^\lambda$
($p, \lambda > 0$, $q \ge 0$, $r \in \mathbb{R}_{\ge 0}$ with $r = 0 \lor q > 0$) under range
inclusions $T(K) \subseteq A(K)$ and $S(K) \subseteq B(K)$ and completeness of any of $T(K)$,
$S(K)$, $A(K)$, or $B(K)$. -/
theorem theorem_2_5 {X : Type*} [MetricSpace X] {K : Set X}
    (hKne : K.Nonempty) {A B S T : X → X}
    (hAK : MapsTo A K K) (hBK : MapsTo B K K) (hSK : MapsTo S K K) (hTK : MapsTo T K K)
    {φ : ℝ≥0 → ℝ≥0} (hφ : IsContractiveGauge φ)
    {p q lam : ℝ} {r : ℝ≥0} (hp : 0 < p) (hq : 0 ≤ q) (hlam : 0 < lam) (hrq : r = 0 ∨ 0 < q)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K,
      (nndist (S x) (T y) ^ p + r * nndist (S x) (T y) ^ q) ^ lam ≤
        φ (bivariateMaxTerm (fun u : ℝ≥0 × ℝ≥0 ↦ (u.1 ^ p + r * u.2 ^ q) ^ lam) A B S T x y))
    (hwAS : Function.WeaklyCompatible (hAK.restrict A K K) (hSK.restrict S K K))
    (hwBT : Function.WeaklyCompatible (hBK.restrict B K K) (hTK.restrict T K K))
    (hTA_sub : T '' K ⊆ A '' K) (hSB_sub : S '' K ⊆ B '' K)
    (hcomp : IsComplete (T '' K) ∨ IsComplete (S '' K) ∨
      IsComplete (A '' K) ∨ IsComplete (B '' K)) :
    ∃! z, z ∈ K ∧ A z = z ∧ B z = z ∧ S z = z ∧ T z = z :=
  existsUnique_commonFixedPt_of_range_subset hKne hAK hBK hSK hTK
    (isBivariateAuxiliary_rpow_add_mul_rpow hp hq hlam hrq) hφ hcontr hwAS hwBT
    hTA_sub hSB_sub hcomp

/-- **Remark 2.6(v) (`arXiv:2508.08260`)**: specializing Theorem 2.5 to
$K = X$, $A = B = \mathrm{id}$, $S = T$, $p = \lambda = 1$, $r = 0$, $q = 1$, and
$\varphi(t) = c t$ ($0 \le c < 1$) yields Banach's contraction mapping principle on any nonempty
complete metric space. -/
theorem remark_2_6_banach {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} {c : ℝ≥0} (hc : c < 1)
    (hcontr : ∀ x y : X, nndist (T x) (T y) ≤ c * nndist x y) :
    ∃! z : X, T z = z := by
  have hsolve : ∀ {c' : ℝ≥0}, 0 < c' → c' < 1 →
      (∀ x y : X, nndist (T x) (T y) ≤ c' * nndist x y) → ∃! z : X, T z = z := by
    intro c' hc0 hc1 hcontr'
    obtain ⟨z, ⟨_, _, _, _, hTz⟩, huniq⟩ :=
      theorem_2_5 (K := univ) univ_nonempty (A := id) (B := id) (S := T) (T := T)
        (mapsTo_univ id univ) (mapsTo_univ id univ) (mapsTo_univ T univ) (mapsTo_univ T univ)
        (isContractiveGauge_const_mul hc0 hc1) (p := 1) (q := 1) (lam := 1) (r := 0)
        zero_lt_one zero_le_one zero_lt_one (Or.inl rfl)
        (fun x _ y _ ↦ by
          simp only [NNReal.rpow_one, zero_mul, add_zero]
          refine (hcontr' x y).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
          rw [bivariateMaxTerm_def]
          simp only [id_eq]
          exact le_max_left _ _)
        (Function.weaklyCompatible_id_left _) (Function.weaklyCompatible_id_left _)
        (by simp) (by simp)
        (Or.inr (Or.inr (Or.inl (by simpa using completeSpace_iff_isComplete_univ.mp ‹_›))))
    exact ⟨z, hTz, fun w hw ↦ huniq w ⟨mem_univ w, rfl, rfl, hw, hw⟩⟩
  by_cases hc0 : 0 < c
  · exact hsolve hc0 hc hcontr
  · have hc_eq : c = 0 := le_antisymm (not_lt.mp hc0) zero_le
    refine hsolve (c' := 1 / 2) (by norm_num) (by norm_num) fun x y ↦ ?_
    have h0 := hcontr x y
    rw [hc_eq, zero_mul, nonpos_iff_eq_zero] at h0
    rw [h0]
    exact zero_le

/-- **Remark 2.6(i) (`arXiv:2508.08260`)**: combining Theorem 2.5
($p = \lambda = 1$, $r = q = 0$) with upper semicontinuous contractive-gauge majorization
(`exists_contractiveGauge_of_upperSemicontinuous`) yields unique common fixed points under
upper semicontinuous control gauges $\psi_0 : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ with
$\psi_0(0) = 0$ and $\psi_0(t) < t$ for all $t > 0$. -/
theorem remark_2_6_boyd_wong {X : Type*} [MetricSpace X] {K : Set X}
    (hKne : K.Nonempty) {A B S T : X → X}
    (hAK : MapsTo A K K) (hBK : MapsTo B K K) (hSK : MapsTo S K K) (hTK : MapsTo T K K)
    {ψ₀ : ℝ≥0 → ℝ≥0} (hψ₀_usc : UpperSemicontinuous ψ₀) (hψ₀_zero : ψ₀ 0 = 0)
    (hψ₀_lt : ∀ t : ℝ≥0, t ≠ 0 → ψ₀ t < t)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K,
      nndist (S x) (T y) ≤
        ψ₀ (bivariateMaxTerm Prod.fst A B S T x y))
    (hwAS : Function.WeaklyCompatible (hAK.restrict A K K) (hSK.restrict S K K))
    (hwBT : Function.WeaklyCompatible (hBK.restrict B K K) (hTK.restrict T K K))
    (hTA_sub : T '' K ⊆ A '' K) (hSB_sub : S '' K ⊆ B '' K)
    (hcomp : IsComplete (T '' K) ∨ IsComplete (S '' K) ∨
      IsComplete (A '' K) ∨ IsComplete (B '' K)) :
    ∃! z, z ∈ K ∧ A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  obtain ⟨φ, hφ_mem, hφ_ge⟩ :=
    exists_contractiveGauge_of_upperSemicontinuous hψ₀_usc hψ₀_zero hψ₀_lt
  exact existsUnique_commonFixedPt_of_range_subset hKne hAK hBK hSK hTK
    isBivariateAuxiliary_fst (mem_contractiveGaugeSet_iff.mp hφ_mem)
    (fun x hx y hy ↦ (hcontr x hx y hy).trans (hφ_ge _))
    hwAS hwBT hTA_sub hSB_sub hcomp

end Corollaries

end

end Papers.arxiv_2508_08260
