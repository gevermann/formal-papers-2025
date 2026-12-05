module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Non-Archimedean Neumann problem: weak and strong solutions", arXiv:2508.20548 (v1),
   https://arxiv.org/abs/2508.20548v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20548.FractionalSobolev
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compact Embedding of Nonarchimedean Fractional Sobolev Spaces into $L^2(B_N)$

Formalization of Proposition 3.2 (second `\label{prop1}`, `\eqref{3-5}`–`\eqref{3-9}`) in
Section 3 of Alexandra V. Antoniouk and Anatoly N. Kochubei, *Non-Archimedean Neumann problem:
weak and strong solutions* (`arXiv:2508.20548v1`) under standard Lean axioms.

Over a nonarchimedean local field $K$ with residue cardinality $q = \lvert \kappa_K \rvert$,
closed ball $\Omega = B_N(K^n)$, and fractional order $\alpha > 0$, this module constructs:

1. Translated ultrametric coset balls $x + B_M(K^n)$ (`cosetBall`), their Haar volume $q^{n M}$,
   ultrametric coincidence/disjointness, and finite pairwise-disjoint coset-ball partitions of
   $B_N(K^n)$ for $M \le N$ (`\eqref{3-6a}`).
2. The piecewise-constant coset-ball averaging operator $P_M$ (`ballCosetAvg`,
   `ballCosetProjector`), proving $L^2(B_N)$-contractivity, projection idempotence (`\eqref{3-7}`),
   finite-dimensional range, and total boundedness of images of bounded sets.
3. The ultrametric $L^2(B_N)$ oscillation bound (`\eqref{3-8}`) and three-term approximation
   inequality (`\eqref{3-9}`).
4. Total boundedness and precompactness in $L^2(B_N(K^n))$ of bounded sets with uniformly bounded
   interior Gagliardo energy, Proposition 3.2 on $H^\alpha_{B_N(K^n), 0}$ and
   $H^\alpha_{B_N(K^n), \rho}$, and compactness of the restriction operator
   `FractionalSobolevSpace.toL2BallCLM`.

## Main declarations

* `Papers.arxiv_2508_20548.cosetBall`, `Papers.arxiv_2508_20548.measureReal_cosetBall`,
  `Papers.arxiv_2508_20548.exists_cosetBall_partition`: ultrametric coset balls and finite
  disjoint partitions of $B_N(K^n)$.
* `Papers.arxiv_2508_20548.ballCosetAvg`, `Papers.arxiv_2508_20548.ballCosetProjector`,
  `Papers.arxiv_2508_20548.norm_ballCosetProjector_le`,
  `Papers.arxiv_2508_20548.finiteDimensional_range_ballCosetProjector`: piecewise-constant
  averaging projector $P_M$ on $L^2(B_N(K^n))$.
* `Papers.arxiv_2508_20548.norm_sub_ballCosetProjector_sq_le`: ultrametric oscillation estimate
  $\lVert f - P_M f \rVert_{L^2(B_N)}^2 \le (q^M)^\alpha \iint_{B_N \times B_N}
  \lvert u(x) - u(y) \rvert^2 / \lVert x - y \rVert_{K^n}^{n + \alpha}\, dx\, dy$.
* `Papers.arxiv_2508_20548.totallyBounded_l2Ball_of_bdd_and_interior_gagliardo`,
  `Papers.arxiv_2508_20548.isCompact_closure_l2Ball_of_bdd_and_interior_gagliardo`,
  `Papers.arxiv_2508_20548.isCompact_closure_toL2Ball_image_of_bdd_gagliardo`,
  `Papers.arxiv_2508_20548.isCompact_closure_toL2Ball_image`,
  `Papers.arxiv_2508_20548.isCompactOperator_toL2BallCLM`: Proposition 3.2 compact embedding.

## Source correspondence

* `Neumann_AK-10.tex`:
  - `\eqref{3-6a}`: `cosetBall`, `cosetBall_eq_of_mem`, `disjoint_cosetBall_of_notMem`,
    `measureReal_cosetBall`, `exists_cosetBall_partition`.
  - `\eqref{3-7}`: `ballCosetAvg`, `ballCosetProjector`, `norm_ballCosetProjector_le`,
    `ballCosetProjector_idem`, `finiteDimensional_range_ballCosetProjector`,
    `totallyBounded_image_ballCosetProjector`.
  - `\eqref{3-8}`: `norm_sub_ballCosetProjector_sq_le`.
  - `\eqref{3-9}`, Proposition 3.2 (second `\label{prop1}`, `\eqref{3-5}`, `\eqref{3-6}`):
    `norm_sub_le_of_ballCosetProjector`,
    `totallyBounded_l2Ball_of_bdd_and_interior_gagliardo`,
    `isCompact_closure_l2Ball_of_bdd_and_interior_gagliardo`,
    `isCompact_closure_toL2Ball_image_of_bdd_gagliardo`,
    `isCompact_closure_toL2Ball_image`,
    `isCompactOperator_toL2BallCLM`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel VladimirovTaibleson
open scoped ENNReal NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2508_20548

/-! ### Ultrametric Coset Balls and Finite Partition (`\eqref{3-6a}`) -/

section CosetBalls

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Translated closed ultrametric ball $x + B_M(K^n) = \{y \in K^n \mid y - x \in B_M(K^n)\}$
of radius $q^M$ centered at $x \in K^n$. -/
def cosetBall (n : ℕ) (M : ℤ) (x : Fin n → K) : Set (Fin n → K) :=
  (fun y ↦ y - x) ⁻¹' localClosedBall K n M

theorem cosetBall_def (n : ℕ) (M : ℤ) (x : Fin n → K) :
    cosetBall K n M x = (fun y ↦ y - x) ⁻¹' localClosedBall K n M := by
  rfl

variable {K}

@[simp]
theorem mem_cosetBall_iff {n : ℕ} {M : ℤ} {x y : Fin n → K} :
    y ∈ cosetBall K n M x ↔ localSupNorm K n (y - x) ≤ (Nat.card 𝓀[K] : ℝ) ^ M :=
  Iff.rfl

/-- Every center $x \in K^n$ belongs to its own coset ball `cosetBall K n M x`. -/
theorem self_mem_cosetBall (n : ℕ) (M : ℤ) (x : Fin n → K) :
    x ∈ cosetBall K n M x := by
  simpa [cosetBall_def] using zero_mem_localClosedBall (K := K) n M

/-- Every coset ball `cosetBall K n M x` is open in $K^n$. -/
theorem isOpen_cosetBall (n : ℕ) (M : ℤ) (x : Fin n → K) :
    IsOpen (cosetBall K n M x) :=
  (isOpen_localClosedBall n M).preimage (continuous_id.sub continuous_const)

/-- Every coset ball `cosetBall K n M x` is Borel measurable. -/
theorem measurableSet_cosetBall [MeasurableSpace K] [OpensMeasurableSpace K]
    (n : ℕ) (M : ℤ) (x : Fin n → K) :
    MeasurableSet (cosetBall K n M x) :=
  (isOpen_cosetBall n M x).measurableSet

/-- For $M \le N$ and $x \in B_N(K^n)$, the coset ball $x + B_M(K^n)$ lies inside $B_N(K^n)$. -/
theorem cosetBall_subset_localClosedBall {n : ℕ} {M N : ℤ} {x : Fin n → K}
    (hMN : M ≤ N) (hx : x ∈ localClosedBall K n N) :
    cosetBall K n M x ⊆ localClosedBall K n N := by
  intro y hy
  have hyx : y - x ∈ localClosedBall K n N :=
    localClosedBall_monotone n hMN hy
  simpa [sub_add_cancel] using add_mem_localClosedBall hyx hx

/-- Every point of an ultrametric coset ball is a center of the same ball. -/
theorem cosetBall_eq_of_mem {n : ℕ} {M : ℤ} {x y : Fin n → K}
    (hy : y ∈ cosetBall K n M x) :
    cosetBall K n M y = cosetBall K n M x := by
  ext z
  simp only [cosetBall_def, mem_preimage]
  refine ⟨fun hzy ↦ ?_, fun hzx ↦ ?_⟩
  · simpa [sub_add_sub_cancel] using add_mem_localClosedBall hzy hy
  · simpa [sub_sub_sub_cancel_right] using sub_mem_localClosedBall hzx hy

/-- Two coset balls of the same radius are disjoint whenever one center lies outside the other. -/
theorem disjoint_cosetBall_of_notMem {n : ℕ} {M : ℤ} {x y : Fin n → K}
    (hy : y ∉ cosetBall K n M x) :
    Disjoint (cosetBall K n M x) (cosetBall K n M y) := by
  rw [Set.disjoint_left]
  intro z hzx hzy
  apply hy
  change y - x ∈ localClosedBall K n M
  have hsub := sub_mem_localClosedBall (K := K) (n := n) (N := M) hzx hzy
  simpa [sub_sub_sub_cancel_left] using hsub

/-- Translation-invariant `ℝ≥0∞` Haar volume of `cosetBall K n M x`. -/
@[simp]
theorem localVecAddHaar_cosetBall [MeasurableSpace K] [BorelSpace K]
    (n : ℕ) (M : ℤ) (x : Fin n → K) :
    localVecAddHaar K n (cosetBall K n M x) = ((Nat.card 𝓀[K] : ℝ≥0∞) ^ M) ^ n := by
  have hpre : cosetBall K n M x = (fun y ↦ y + -x) ⁻¹' localClosedBall K n M := by
    ext y; simp [cosetBall_def, sub_eq_add_neg]
  rw [hpre, measure_preimage_add_right, localVecAddHaar_localClosedBall]

/-- Exact real Haar volume $\mu_{K^n}(x + B_M(K^n)) = q^{n M}$. -/
@[simp]
theorem measureReal_cosetBall [MeasurableSpace K] [BorelSpace K]
    (n : ℕ) (M : ℤ) (x : Fin n → K) :
    (localVecAddHaar K n).real (cosetBall K n M x) =
      (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * M) := by
  have hpre : cosetBall K n M x = (fun y ↦ y + -x) ⁻¹' localClosedBall K n M := by
    ext y; simp [cosetBall_def, sub_eq_add_neg]
  rw [Measure.real, hpre, measure_preimage_add_right, ← Measure.real,
    measureReal_localVecAddHaar_localClosedBall]

private lemma dedup_cosetBalls {n : ℕ} (M : ℤ) (s : Finset (Fin n → K)) :
    ∃ t ⊆ s,
      (t : Set (Fin n → K)).PairwiseDisjoint (cosetBall K n M) ∧
      (⋃ c ∈ s, cosetBall K n M c) = ⋃ c ∈ t, cosetBall K n M c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, by simp, rfl⟩
  | @insert a s _ ih =>
    obtain ⟨t, hts, hdisj, hunion⟩ := ih
    by_cases hmem : ∃ c ∈ t, a ∈ cosetBall K n M c
    · obtain ⟨c, hct, hac⟩ := hmem
      refine ⟨t, hts.trans (Finset.subset_insert a s), hdisj, ?_⟩
      rw [Finset.set_biUnion_insert, hunion, cosetBall_eq_of_mem hac]
      exact union_eq_self_of_subset_left (subset_biUnion_of_mem hct)
    · push Not at hmem
      have hat : a ∉ t := fun hat ↦ hmem a hat (self_mem_cosetBall n M a)
      refine ⟨insert a t, Finset.insert_subset_insert a hts, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hat]
        refine ⟨hdisj, fun c hct ↦ ?_⟩
        exact (disjoint_cosetBall_of_notMem (hmem c hct)).symm
      · rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, hunion]

/-- **Finite ultrametric coset-ball partition (`\eqref{3-6a}`):** for every $M \le N$, the closed
ball $B_N(K^n)$ decomposes into a finite pairwise-disjoint union of coset balls of radius $q^M$. -/
theorem exists_cosetBall_partition {n : ℕ} {M N : ℤ} (hMN : M ≤ N) :
    ∃ centers : Finset (Fin n → K),
      (∀ c ∈ centers, c ∈ localClosedBall K n N) ∧
      (centers : Set (Fin n → K)).PairwiseDisjoint (cosetBall K n M) ∧
      localClosedBall K n N = ⋃ c ∈ centers, cosetBall K n M c := by
  classical
  obtain ⟨u, hu_cover⟩ := (isCompact_localClosedBall (K := K) n N).elim_finite_subcover
    (fun x : localClosedBall K n N ↦ cosetBall K n M x.1)
    (fun x ↦ isOpen_cosetBall n M x.1)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, self_mem_cosetBall n M x⟩)
  let s : Finset (Fin n → K) := u.image Subtype.val
  have hs_mem : ∀ c ∈ s, c ∈ localClosedBall K n N := by
    intro c hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    exact x.2
  have hs_cover : localClosedBall K n N ⊆ ⋃ c ∈ s, cosetBall K n M c := by
    intro x hx
    obtain ⟨y, hyu, hxy⟩ := mem_iUnion₂.mp (hu_cover hx)
    exact mem_iUnion₂.mpr ⟨y.1, Finset.mem_image_of_mem Subtype.val hyu, hxy⟩
  obtain ⟨centers, hsub, hdisj, hunion⟩ := dedup_cosetBalls M s
  have hc_mem : ∀ c ∈ centers, c ∈ localClosedBall K n N := fun c hc ↦ hs_mem c (hsub hc)
  refine ⟨centers, hc_mem, hdisj, Subset.antisymm (hunion ▸ hs_cover) ?_⟩
  exact iUnion₂_subset fun c hc ↦ cosetBall_subset_localClosedBall hMN (hc_mem c hc)

end CosetBalls

/-! ### Piecewise-Constant Averaging Projector $P_M$ (`\eqref{3-7}`) -/

section CosetProjector

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Pointwise coset-ball averaging operator on $B_N(K^n)$:
$$P_M(f)(x) = \begin{cases}
  q^{-n M} \int_{x + B_M(K^n)} f(y)\, d\mu_{K^n}(y), & x \in B_N(K^n),\\
  0, & x \notin B_N(K^n).
\end{cases}$$ -/
noncomputable def ballCosetAvg (n : ℕ) (N M : ℤ) (f : (Fin n → K) → ℝ) (x : Fin n → K) : ℝ :=
  (localClosedBall K n N).indicator
    (fun y ↦ ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * M))⁻¹ *
      ∫ z in cosetBall K n M y, f z ∂(localVecAddHaar K n)) x

theorem ballCosetAvg_def (n : ℕ) (N M : ℤ) (f : (Fin n → K) → ℝ) (x : Fin n → K) :
    ballCosetAvg K n N M f x =
      (localClosedBall K n N).indicator
        (fun y ↦ ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * M))⁻¹ *
          ∫ z in cosetBall K n M y, f z ∂(localVecAddHaar K n)) x := by
  rfl

variable {K}

theorem ballCosetAvg_of_mem {n : ℕ} {N M : ℤ} (f : (Fin n → K) → ℝ) {x : Fin n → K}
    (hx : x ∈ localClosedBall K n N) :
    ballCosetAvg K n N M f x =
      ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * M))⁻¹ *
        ∫ y in cosetBall K n M x, f y ∂(localVecAddHaar K n) := by
  rw [ballCosetAvg_def, Set.indicator_of_mem hx]

@[simp]
theorem ballCosetAvg_of_notMem {n : ℕ} {N M : ℤ} (f : (Fin n → K) → ℝ) {x : Fin n → K}
    (hx : x ∉ localClosedBall K n N) :
    ballCosetAvg K n N M f x = 0 := by
  rw [ballCosetAvg_def, Set.indicator_of_notMem hx]

/-- On every coset ball $c + B_M(K^n) \subseteq B_N(K^n)$ ($M \le N$, $c \in B_N(K^n)$),
`ballCosetAvg K n N M f` takes the constant value `ballCosetAvg K n N M f c`. -/
theorem ballCosetAvg_eq_on_cosetBall {n : ℕ} {N M : ℤ} (hMN : M ≤ N)
    {c x : Fin n → K} (hc : c ∈ localClosedBall K n N) (hx : x ∈ cosetBall K n M c)
    (f : (Fin n → K) → ℝ) :
    ballCosetAvg K n N M f x = ballCosetAvg K n N M f c := by
  have hxN : x ∈ localClosedBall K n N := cosetBall_subset_localClosedBall hMN hc hx
  rw [ballCosetAvg_of_mem f hxN, ballCosetAvg_of_mem f hc, cosetBall_eq_of_mem hx]

private lemma ballCosetAvg_eq_sum_indicator {n : ℕ} {N M : ℤ} (hMN : M ≤ N)
    {centers : Finset (Fin n → K)}
    (hc_mem : ∀ c ∈ centers, c ∈ localClosedBall K n N)
    (hdisj : (centers : Set (Fin n → K)).PairwiseDisjoint (cosetBall K n M))
    (hcover : localClosedBall K n N = ⋃ c ∈ centers, cosetBall K n M c)
    (f : (Fin n → K) → ℝ) :
    ballCosetAvg K n N M f =
      fun x ↦ ∑ c ∈ centers,
        (cosetBall K n M c).indicator (fun _ ↦ ballCosetAvg K n N M f c) x := by
  ext x
  by_cases hx : x ∈ localClosedBall K n N
  · have hx' : x ∈ ⋃ c ∈ centers, cosetBall K n M c := hcover ▸ hx
    obtain ⟨c₀, hc₀, hxc₀⟩ := mem_iUnion₂.mp hx'
    rw [Finset.sum_eq_single c₀]
    · rw [Set.indicator_of_mem hxc₀, ballCosetAvg_eq_on_cosetBall hMN (hc_mem c₀ hc₀) hxc₀]
    · intro c hc hne
      have hnot : x ∉ cosetBall K n M c :=
        Set.disjoint_left.mp (hdisj hc₀ hc hne.symm) hxc₀
      exact Set.indicator_of_notMem hnot _
    · intro hnot; exact absurd hc₀ hnot
  · rw [ballCosetAvg_of_notMem f hx, eq_comm]
    refine Finset.sum_eq_zero fun c hc ↦ Set.indicator_of_notMem (fun hxc ↦ hx ?_) _
    exact cosetBall_subset_localClosedBall hMN (hc_mem c hc) hxc

private lemma measurable_ballCosetAvg {n : ℕ} {N M : ℤ} (hMN : M ≤ N)
    (f : (Fin n → K) → ℝ) :
    Measurable (ballCosetAvg K n N M f) := by
  obtain ⟨centers, hc_mem, hdisj, hcover⟩ := exists_cosetBall_partition (K := K) (n := n) hMN
  rw [ballCosetAvg_eq_sum_indicator hMN hc_mem hdisj hcover]
  exact Finset.measurable_sum centers fun c _ ↦
    measurable_const.indicator (measurableSet_cosetBall n M c)

omit [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] in
private lemma memLp_finset_sum_fun {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hf_s : ∀ i ∈ s, MemLp (f i) p μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert has]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih hf_s)

private lemma memLp_ballCosetAvg {n : ℕ} {N M : ℤ} (hMN : M ≤ N)
    (f : (Fin n → K) → ℝ) :
    MemLp (ballCosetAvg K n N M f) 2
      ((localVecAddHaar K n).restrict (localClosedBall K n N)) := by
  set μN := (localVecAddHaar K n).restrict (localClosedBall K n N)
  have hfin : μN univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_localClosedBall n N).measure_lt_top
  obtain ⟨centers, hc_mem, hdisj, hcover⟩ := exists_cosetBall_partition (K := K) (n := n) hMN
  rw [ballCosetAvg_eq_sum_indicator hMN hc_mem hdisj hcover]
  refine memLp_finset_sum_fun centers fun c _ ↦ ?_
  exact memLp_indicator_const 2 (measurableSet_cosetBall n M c).nullMeasurableSet
    (ballCosetAvg K n N M f c) (Or.inr ((measure_mono (subset_univ _)).trans_lt hfin).ne)

private lemma ballCosetAvg_congr_ae {n : ℕ} {N M : ℤ} (hMN : M ≤ N)
    {f g : (Fin n → K) → ℝ}
    (hfg : f =ᵐ[(localVecAddHaar K n).restrict (localClosedBall K n N)] g) :
    ballCosetAvg K n N M f = ballCosetAvg K n N M g := by
  ext x
  by_cases hx : x ∈ localClosedBall K n N
  · rw [ballCosetAvg_of_mem f hx, ballCosetAvg_of_mem g hx]
    congr 1
    exact integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset (cosetBall_subset_localClosedBall hMN hx) hfg)
  · rw [ballCosetAvg_of_notMem f hx, ballCosetAvg_of_notMem g hx]

private lemma sq_setIntegral_le_measureReal_mul_setIntegral_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (hμs_lt : μ s < ∞) (hμs_pos : 0 < μ.real s)
    {g : X → ℝ} (hg : MemLp g 2 (μ.restrict s)) :
    (∫ y in s, g y ∂μ) ^ 2 ≤ μ.real s * ∫ y in s, g y ^ 2 ∂μ := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hμs_lt⟩
  have hg1 : Integrable g (μ.restrict s) := hg.integrable one_le_two
  have hg2 : Integrable (fun y ↦ g y ^ 2) (μ.restrict s) := hg.integrable_sq
  set I := ∫ y in s, g y ∂μ
  set m := (μ.real s)⁻¹ * I
  have hnonneg : 0 ≤ ∫ y in s, (g y - m) ^ 2 ∂μ :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hexp : (fun y ↦ (g y - m) ^ 2) =
      fun y ↦ (g y ^ 2 - 2 * m * g y) + m ^ 2 := by
    ext y; ring
  have hint_sub : Integrable (fun y ↦ g y ^ 2 - 2 * m * g y) (μ.restrict s) :=
    hg2.sub (hg1.const_mul (2 * m))
  rw [hexp, integral_add hint_sub (integrable_const (m ^ 2)),
    integral_sub hg2 (hg1.const_mul (2 * m)), integral_const_mul,
    setIntegral_const, smul_eq_mul] at hnonneg
  have hm : μ.real s * m = I := mul_inv_cancel_left₀ hμs_pos.ne' I
  have hmul : 0 ≤ μ.real s * ((∫ y in s, g y ^ 2 ∂μ) - 2 * m * I + μ.real s * m ^ 2) :=
    mul_nonneg hμs_pos.le hnonneg
  have halg : μ.real s * ((∫ y in s, g y ^ 2 ∂μ) - 2 * m * I + μ.real s * m ^ 2) =
      μ.real s * (∫ y in s, g y ^ 2 ∂μ) - I ^ 2 := by
    calc μ.real s * ((∫ y in s, g y ^ 2 ∂μ) - 2 * m * I + μ.real s * m ^ 2)
      _ = μ.real s * (∫ y in s, g y ^ 2 ∂μ) - 2 * (μ.real s * m) * I +
            (μ.real s * m) ^ 2 := by ring
      _ = μ.real s * (∫ y in s, g y ^ 2 ∂μ) - I ^ 2 := by rw [hm]; ring
  linarith

private lemma l2_ball_norm_sq_eq_setIntegral {n : ℕ} {N : ℤ}
    (f : Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    {u : (Fin n → K) → ℝ}
    (hu : u =ᵐ[(localVecAddHaar K n).restrict (localClosedBall K n N)] f) :
    ‖f‖ ^ 2 = ∫ x in localClosedBall K n N, u x ^ 2 ∂(localVecAddHaar K n) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu] with x hx
  simp [hx, sq]

private lemma norm_ballCosetAvg_toLp_le {n : ℕ} {N M : ℤ} (hMN : M ≤ N)
    (f : Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) :
    ‖(memLp_ballCosetAvg hMN f).toLp (ballCosetAvg K n N M f)‖ ≤ ‖f‖ := by
  let μ := localVecAddHaar K n
  let Ω := localClosedBall K n N
  have hfinΩ : IsFiniteMeasure (μ.restrict Ω) :=
    ⟨by simpa using (isCompact_localClosedBall (K := K) n N).measure_lt_top⟩
  obtain ⟨centers, hc_mem, hdisj, hcover⟩ := exists_cosetBall_partition (K := K) (n := n) hMN
  let Pf := (memLp_ballCosetAvg hMN f).toLp (ballCosetAvg K n N M f)
  have hPf_sq : ‖Pf‖ ^ 2 = ∫ x in Ω, (ballCosetAvg K n N M f x) ^ 2 ∂μ :=
    l2_ball_norm_sq_eq_setIntegral Pf (MemLp.coeFn_toLp (memLp_ballCosetAvg hMN f)).symm
  have hf_sq : ‖f‖ ^ 2 = ∫ x in Ω, (f x) ^ 2 ∂μ :=
    l2_ball_norm_sq_eq_setIntegral f EventuallyEq.rfl
  have hint_Pf : IntegrableOn (fun x ↦ (ballCosetAvg K n N M f x) ^ 2) Ω μ :=
    (memLp_ballCosetAvg hMN f).integrable_sq
  have hint_f : IntegrableOn (fun x ↦ (f x) ^ 2) Ω μ := (Lp.memLp f).integrable_sq
  have hsum_Pf : ∫ x in Ω, (ballCosetAvg K n N M f x) ^ 2 ∂μ =
      ∑ c ∈ centers, ∫ x in cosetBall K n M c, (ballCosetAvg K n N M f x) ^ 2 ∂μ := by
    let gPf : (Fin n → K) → ℝ := fun x ↦ (ballCosetAvg K n N M f x) ^ 2
    change ∫ x in Ω, gPf x ∂μ = ∑ c ∈ centers, ∫ x in cosetBall K n M c, gPf x ∂μ
    conv_lhs => dsimp only [Ω]; rw [hcover]
    exact integral_biUnion_finset centers (fun c _ ↦ measurableSet_cosetBall n M c) hdisj
      fun c hc ↦ (hint_Pf : IntegrableOn gPf Ω μ).mono_set
        (cosetBall_subset_localClosedBall hMN (hc_mem c hc))
  have hsum_f : ∫ x in Ω, (f x) ^ 2 ∂μ =
      ∑ c ∈ centers, ∫ x in cosetBall K n M c, (f x) ^ 2 ∂μ := by
    let gf : (Fin n → K) → ℝ := fun x ↦ (f x) ^ 2
    change ∫ x in Ω, gf x ∂μ = ∑ c ∈ centers, ∫ x in cosetBall K n M c, gf x ∂μ
    conv_lhs => dsimp only [Ω]; rw [hcover]
    exact integral_biUnion_finset centers (fun c _ ↦ measurableSet_cosetBall n M c) hdisj
      fun c hc ↦ (hint_f : IntegrableOn gf Ω μ).mono_set
        (cosetBall_subset_localClosedBall hMN (hc_mem c hc))
  have hle : ‖Pf‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [hPf_sq, hf_sq, hsum_Pf, hsum_f]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    set Q := cosetBall K n M c
    have hcN := hc_mem c hc
    have hQ_sub : Q ⊆ Ω := cosetBall_subset_localClosedBall hMN hcN
    have hQ_lt : μ Q < ∞ :=
      (measure_mono hQ_sub).trans_lt (isCompact_localClosedBall n N).measure_lt_top
    have hvol_pos : 0 < (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * M) :=
      zpow_pos (Nat.cast_pos.mpr Nat.card_pos) _
    have hQ_pos : 0 < μ.real Q := by rwa [measureReal_cosetBall]
    have hconst : EqOn (fun x ↦ (ballCosetAvg K n N M f x) ^ 2)
        (fun _ ↦ (ballCosetAvg K n N M f c) ^ 2) Q :=
      fun x hx ↦ by dsimp only; rw [ballCosetAvg_eq_on_cosetBall hMN hcN hx]
    rw [setIntegral_congr_fun (measurableSet_cosetBall n M c) hconst, setIntegral_const,
      smul_eq_mul, ballCosetAvg_of_mem f hcN, ← measureReal_cosetBall n M c]
    have hcs := sq_setIntegral_le_measureReal_mul_setIntegral_sq hQ_lt hQ_pos
      ((Lp.memLp f).mono_measure (Measure.restrict_mono hQ_sub le_rfl))
    calc μ.real Q * ((μ.real Q)⁻¹ * ∫ y in Q, f y ∂μ) ^ 2
      _ = (μ.real Q)⁻¹ * (∫ y in Q, f y ∂μ) ^ 2 := by
            field_simp [hQ_pos.ne']
      _ ≤ (μ.real Q)⁻¹ * (μ.real Q * ∫ y in Q, f y ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hQ_pos.le)
      _ = ∫ y in Q, f y ^ 2 ∂μ := inv_mul_cancel_left₀ hQ_pos.ne' _
  dsimp only [Pf] at hle
  nlinarith [norm_nonneg ((memLp_ballCosetAvg hMN f).toLp (ballCosetAvg K n N M f)), norm_nonneg f]

variable (K)

/-- Continuous linear coset-ball averaging projector
$P_M : L^2(B_N(K^n)) \to_L L^2(B_N(K^n))$ for $M \le N$. -/
noncomputable def ballCosetProjector (n : ℕ) (N M : ℤ) (hMN : M ≤ N) :
    Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) →L[ℝ]
      Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_ballCosetAvg hMN f).toLp (ballCosetAvg K n N M f)
      map_add' := fun f g ↦ by
        let μ := localVecAddHaar K n
        let Ω := localClosedBall K n N
        have : IsFiniteMeasure (μ.restrict Ω) :=
          ⟨by simpa using (isCompact_localClosedBall (K := K) n N).measure_lt_top⟩
        have hfg_int : ∀ x ∈ Ω,
            IntegrableOn f (cosetBall K n M x) μ ∧ IntegrableOn g (cosetBall K n M x) μ := by
          intro x hx
          have hsub := cosetBall_subset_localClosedBall hMN hx
          exact ⟨((Lp.memLp f).integrable one_le_two).mono_measure
              (Measure.restrict_mono hsub le_rfl),
            ((Lp.memLp g).integrable one_le_two).mono_measure
              (Measure.restrict_mono hsub le_rfl)⟩
        have hadd_avg : ballCosetAvg K n N M (f + g : Lp ℝ 2 (μ.restrict Ω)) =
            ballCosetAvg K n N M f + ballCosetAvg K n N M g := by
          rw [ballCosetAvg_congr_ae hMN (Lp.coeFn_add f g)]
          ext x
          by_cases hx : x ∈ Ω
          · simp only [Pi.add_apply, ballCosetAvg_of_mem _ hx]
            rw [← mul_add, ← integral_add (hfg_int x hx).1 (hfg_int x hx).2]
          · simp only [Pi.add_apply]
            rw [ballCosetAvg_of_notMem _ hx, ballCosetAvg_of_notMem _ hx,
              ballCosetAvg_of_notMem _ hx, add_zero]
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_ballCosetAvg hMN (f + g)),
          Lp.coeFn_add ((memLp_ballCosetAvg hMN f).toLp _)
            ((memLp_ballCosetAvg hMN g).toLp _),
          MemLp.coeFn_toLp (memLp_ballCosetAvg hMN f),
          MemLp.coeFn_toLp (memLp_ballCosetAvg hMN g)] with x h1 h2 h3 h4
        rw [h1, hadd_avg, Pi.add_apply, h2, Pi.add_apply, h3, h4]
      map_smul' := fun c f ↦ by
        let μ := localVecAddHaar K n
        let Ω := localClosedBall K n N
        have hsmul_avg : ballCosetAvg K n N M (c • f : Lp ℝ 2 (μ.restrict Ω)) =
            c • ballCosetAvg K n N M f := by
          rw [ballCosetAvg_congr_ae hMN (Lp.coeFn_smul c f)]
          ext x
          by_cases hx : x ∈ Ω
          · simp only [Pi.smul_apply, smul_eq_mul, ballCosetAvg_of_mem _ hx]
            change ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * M))⁻¹ *
                (∫ y in cosetBall K n M x, c * f y ∂μ) =
              c * (((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * M))⁻¹ *
                ∫ y in cosetBall K n M x, f y ∂μ)
            rw [integral_const_mul]; ring
          · simp only [Pi.smul_apply, smul_eq_mul]
            rw [ballCosetAvg_of_notMem _ hx, ballCosetAvg_of_notMem _ hx, mul_zero]
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_ballCosetAvg hMN (c • f)),
          Lp.coeFn_smul c ((memLp_ballCosetAvg hMN f).toLp _),
          MemLp.coeFn_toLp (memLp_ballCosetAvg hMN f)] with x h1 h2 h3
        simp only [RingHom.id_apply]
        rw [h1, hsmul_avg, Pi.smul_apply, h2, Pi.smul_apply, h3] }
    1 (fun f ↦ by simpa using norm_ballCosetAvg_toLp_le hMN f)

variable {K}

/-- `ballCosetProjector K n N M hMN f` agrees almost everywhere on $B_N(K^n)$ with
`ballCosetAvg K n N M u` for any representative $u =_{\text{a.e.}} f$. -/
theorem ballCosetProjector_apply_ae_eq {n : ℕ} {N M : ℤ} (hMN : M ≤ N)
    (f : Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    {u : (Fin n → K) → ℝ}
    (hu : u =ᵐ[(localVecAddHaar K n).restrict (localClosedBall K n N)] f) :
    (ballCosetProjector K n N M hMN f : (Fin n → K) → ℝ) =ᵐ[
      (localVecAddHaar K n).restrict (localClosedBall K n N)]
      ballCosetAvg K n N M u := by
  rw [ballCosetAvg_congr_ae hMN hu]
  exact MemLp.coeFn_toLp (memLp_ballCosetAvg hMN f)

/-- $L^2(B_N(K^n))$-contractivity of $P_M$: $\lVert P_M f \rVert_{L^2(B_N)} \le
\lVert f \rVert_{L^2(B_N)}$. -/
theorem norm_ballCosetProjector_le {n : ℕ} {N M : ℤ} (hMN : M ≤ N)
    (f : Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) :
    ‖ballCosetProjector K n N M hMN f‖ ≤ ‖f‖ :=
  norm_ballCosetAvg_toLp_le hMN f

/-- Idempotence $P_M(P_M f) = P_M f$ (`\eqref{3-7}`, constancy of $P_M f$ on each $Q_j$). -/
theorem ballCosetProjector_idem {n : ℕ} {N M : ℤ} (hMN : M ≤ N)
    (f : Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) :
    ballCosetProjector K n N M hMN (ballCosetProjector K n N M hMN f) =
      ballCosetProjector K n N M hMN f := by
  let Ω := localClosedBall K n N
  have hvol_ne : (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * M) ≠ 0 :=
    (zpow_pos (Nat.cast_pos.mpr Nat.card_pos) _).ne'
  have hidem_avg : ballCosetAvg K n N M (ballCosetAvg K n N M f) = ballCosetAvg K n N M f := by
    ext x
    by_cases hx : x ∈ Ω
    · have hconst : EqOn (ballCosetAvg K n N M f)
          (fun _ ↦ ballCosetAvg K n N M f x) (cosetBall K n M x) :=
        fun y hy ↦ ballCosetAvg_eq_on_cosetBall hMN hx hy f
      rw [ballCosetAvg_of_mem _ hx,
        setIntegral_congr_fun (measurableSet_cosetBall n M x) hconst,
        setIntegral_const, measureReal_cosetBall, smul_eq_mul,
        inv_mul_cancel_left₀ hvol_ne]
    · rw [ballCosetAvg_of_notMem _ hx, ballCosetAvg_of_notMem _ hx]
  refine Lp.ext ?_
  filter_upwards [ballCosetProjector_apply_ae_eq hMN
      (ballCosetProjector K n N M hMN f)
      (ballCosetProjector_apply_ae_eq hMN f EventuallyEq.rfl).symm,
    ballCosetProjector_apply_ae_eq hMN f EventuallyEq.rfl] with x h1 h2
  rw [h1, hidem_avg, h2]

/-- The range of `ballCosetProjector K n N M hMN` is finite-dimensional over $\mathbb{R}$,
spanned by the coset-ball indicators on a finite partition of $B_N(K^n)$. -/
theorem finiteDimensional_range_ballCosetProjector {n : ℕ} {N M : ℤ} (hMN : M ≤ N) :
    FiniteDimensional ℝ
      (LinearMap.range (ballCosetProjector K n N M hMN :
        Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) →ₗ[ℝ]
          Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))) := by
  set μN := (localVecAddHaar K n).restrict (localClosedBall K n N)
  have hfin : μN univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_localClosedBall n N).measure_lt_top
  obtain ⟨centers, hc_mem, hdisj, hcover⟩ := exists_cosetBall_partition (K := K) (n := n) hMN
  have hind_mem : ∀ c : centers,
      MemLp ((cosetBall K n M c.1).indicator fun _ ↦ (1 : ℝ)) 2 μN := fun c ↦
    memLp_indicator_const 2 (measurableSet_cosetBall n M c.1).nullMeasurableSet 1
      (Or.inr ((measure_mono (subset_univ _)).trans_lt hfin).ne)
  let e : centers → Lp ℝ 2 μN := fun c ↦ (hind_mem c).toLp _
  let Ψ : (centers → ℝ) →ₗ[ℝ] Lp ℝ 2 μN :=
    Fintype.linearCombination ℝ e
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range Ψ) fun g hg ↦ ?_
  obtain ⟨f, rfl⟩ := hg
  refine ⟨fun c ↦ ballCosetAvg K n N M f c.1, ?_⟩
  change ∑ c : centers, ballCosetAvg K n N M f c.1 • e c = ballCosetProjector K n N M hMN f
  refine Lp.ext ?_
  have hsum_coe : (↑(∑ c : centers, ballCosetAvg K n N M f c.1 • e c) :
      (Fin n → K) → ℝ) =ᵐ[μN]
      fun x ↦ ∑ c : centers,
        ballCosetAvg K n N M f c.1 * (cosetBall K n M c.1).indicator (fun _ ↦ (1 : ℝ)) x := by
    have h1 : ∀ c : centers, (↑(ballCosetAvg K n N M f c.1 • e c) : (Fin n → K) → ℝ) =ᵐ[μN]
        fun x ↦ ballCosetAvg K n N M f c.1 *
          (cosetBall K n M c.1).indicator (fun _ ↦ (1 : ℝ)) x := fun c ↦ by
      filter_upwards [Lp.coeFn_smul (ballCosetAvg K n N M f c.1) (e c),
        MemLp.coeFn_toLp (hind_mem c)] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
    have hsum_ae := Lp.coeFn_fun_finsetSum Finset.univ fun c : centers ↦
      ballCosetAvg K n N M f c.1 • e c
    filter_upwards [hsum_ae, ae_all_iff.mpr h1] with x hx1 hx2
    rw [hx1]
    exact Finset.sum_congr rfl fun c _ ↦ hx2 c
  filter_upwards [hsum_coe, ballCosetProjector_apply_ae_eq hMN f EventuallyEq.rfl] with x hx1 hx2
  rw [hx1, hx2, Finset.sum_coe_sort centers (fun c ↦
    ballCosetAvg K n N M f c * (cosetBall K n M c).indicator (fun _ ↦ (1 : ℝ)) x)]
  conv_rhs => rw [ballCosetAvg_eq_sum_indicator hMN hc_mem hdisj hcover f]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hxc : x ∈ cosetBall K n M c <;> simp [hxc]

/-- Image of any bounded subset of $L^2(B_N(K^n))$ under `ballCosetProjector` is totally
bounded (`\eqref{3-7}`). -/
theorem totallyBounded_image_ballCosetProjector {n : ℕ} {N M : ℤ} (hMN : M ≤ N)
    {S : Set (Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))}
    (hS : Bornology.IsBounded S) :
    TotallyBounded (ballCosetProjector K n N M hMN '' S) := by
  set P := ballCosetProjector K n N M hMN
  let V := LinearMap.range P.toLinearMap
  have : FiniteDimensional ℝ V := finiteDimensional_range_ballCosetProjector hMN
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hS
  let T : Set V := {v : V | v.1 ∈ P '' S}
  have hT_bdd : Bornology.IsBounded T := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨R, fun v hv ↦ ?_⟩
    obtain ⟨f, hfS, hfv⟩ := hv
    change ‖v.1‖ ≤ R
    rw [← hfv]
    exact (norm_ballCosetProjector_le hMN f).trans (hR f hfS)
  have hT_tb : TotallyBounded T :=
    (hT_bdd.isCompact_closure).totallyBounded.subset subset_closure
  have himg : P '' S = V.subtypeL '' T := by
    ext g
    refine ⟨fun hg ↦ ?_, fun ⟨v, hv, hvg⟩ ↦ hvg ▸ hv⟩
    obtain ⟨f, hfS, rfl⟩ := hg
    exact ⟨⟨P f, f, rfl⟩, ⟨f, hfS, rfl⟩, rfl⟩
  rw [himg]
  exact hT_tb.image V.subtypeL.uniformContinuous

end CosetProjector

/-! ### Ultrametric Oscillation Estimate (`\eqref{3-8}`) and Precompactness -/

section OscillationAndCompactness

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma zpow_inv_mul_zpow_rpow_eq {n : ℕ} {M : ℤ} {α : ℝ} :
    ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * M))⁻¹ *
      (((Nat.card 𝓀[K] : ℝ) ^ M) ^ ((n : ℝ) + α)) =
      ((Nat.card 𝓀[K] : ℝ) ^ M) ^ α := by
  have hq0 : (0 : ℝ) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  rw [← Real.rpow_intCast (Nat.card 𝓀[K] : ℝ) ((n : ℤ) * M), ← Real.rpow_neg hq0.le,
    ← Real.rpow_intCast (Nat.card 𝓀[K] : ℝ) M, ← Real.rpow_mul hq0.le,
    ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
  congr 1
  push_cast
  ring

/-- **Ultrametric oscillation estimate (`\eqref{3-8}`):** for $M \le N$, $\alpha > 0$, and any
$f \in L^2(B_N(K^n))$ with representative $u =_{\text{a.e.}} f$ on $B_N(K^n)$ whose interior
Gagliardo integrand is integrable on $B_N(K^n) \times B_N(K^n)$,
$$\lVert f - P_M f \rVert_{L^2(B_N)}^2 \le (q^M)^\alpha
  \iint_{B_N(K^n) \times B_N(K^n)}
    \frac{\lvert u(x) - u(y) \rvert^2}{\lVert x - y \rVert_{K^n}^{n + \alpha}}\, dx\, dy.$$ -/
theorem norm_sub_ballCosetProjector_sq_le {n : ℕ} {N M : ℤ} (hMN : M ≤ N)
    {α : ℝ} (hα : 0 < α)
    (f : Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    {u : (Fin n → K) → ℝ}
    (hu : u =ᵐ[(localVecAddHaar K n).restrict (localClosedBall K n N)] f)
    (hint : IntegrableOn
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (u p.1 - u p.2) ^ 2 / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
      (localClosedBall K n N ×ˢ localClosedBall K n N)
      ((localVecAddHaar K n).prod (localVecAddHaar K n))) :
    ‖f - ballCosetProjector K n N M hMN f‖ ^ 2 ≤
      ((Nat.card 𝓀[K] : ℝ) ^ M) ^ α *
        ∫ p in localClosedBall K n N ×ˢ localClosedBall K n N,
          (u p.1 - u p.2) ^ 2 / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)
          ∂((localVecAddHaar K n).prod (localVecAddHaar K n)) := by
  let μ := localVecAddHaar K n
  let Ω := localClosedBall K n N
  set q : ℝ := (Nat.card 𝓀[K] : ℝ)
  set γ : ℝ := q ^ M
  set vol : ℝ := q ^ ((n : ℤ) * M)
  have hq0 : 0 < q := Nat.cast_pos.mpr Nat.card_pos
  have hγ_pos : 0 < γ := zpow_pos hq0 M
  have hvol_pos : 0 < vol := zpow_pos hq0 _
  have hu_memLp : MemLp u 2 (μ.restrict Ω) := (Lp.memLp f).ae_eq hu.symm
  obtain ⟨centers, hc_mem, hdisj, hcover⟩ := exists_cosetBall_partition (K := K) (n := n) hMN
  have hdiff_ae : (fun x ↦ u x - ballCosetAvg K n N M u x) =ᵐ[μ.restrict Ω]
      (f - ballCosetProjector K n N M hMN f : Lp ℝ 2 (μ.restrict Ω)) := by
    filter_upwards [hu, ballCosetProjector_apply_ae_eq hMN f hu,
      Lp.coeFn_sub f (ballCosetProjector K n N M hMN f)] with x hx1 hx2 hx3
    rw [hx3, Pi.sub_apply, hx1, hx2]
  have hnorm_sq : ‖f - ballCosetProjector K n N M hMN f‖ ^ 2 =
      ∫ x in Ω, (u x - ballCosetAvg K n N M u x) ^ 2 ∂μ :=
    l2_ball_norm_sq_eq_setIntegral _ hdiff_ae
  have hint_diff_sq : IntegrableOn (fun x ↦ (u x - ballCosetAvg K n N M u x) ^ 2) Ω μ :=
    ((Lp.memLp (f - ballCosetProjector K n N M hMN f)).ae_eq hdiff_ae.symm).integrable_sq
  have hsum_lhs : ∫ x in Ω, (u x - ballCosetAvg K n N M u x) ^ 2 ∂μ =
      ∑ c ∈ centers, ∫ x in cosetBall K n M c, (u x - ballCosetAvg K n N M u x) ^ 2 ∂μ := by
    conv_lhs => dsimp only [Ω]; rw [hcover]
    exact integral_biUnion_finset centers (fun c _ ↦ measurableSet_cosetBall n M c) hdisj
      fun c hc ↦ hint_diff_sq.mono_set (cosetBall_subset_localClosedBall hMN (hc_mem c hc))
  let K_u : (Fin n → K) × (Fin n → K) → ℝ := fun p ↦
    (u p.1 - u p.2) ^ 2 / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)
  have hpiece : ∀ c ∈ centers,
      ∫ x in cosetBall K n M c, (u x - ballCosetAvg K n N M u x) ^ 2 ∂μ ≤
        γ ^ α * ∫ p in cosetBall K n M c ×ˢ cosetBall K n M c, K_u p ∂(μ.prod μ) := by
    intro c hc
    set Q := cosetBall K n M c
    have hcN := hc_mem c hc
    have hQ_meas : MeasurableSet Q := measurableSet_cosetBall n M c
    have hQ_sub : Q ⊆ Ω := cosetBall_subset_localClosedBall hMN hcN
    have hQ_lt : μ Q < ∞ :=
      (measure_mono hQ_sub).trans_lt (isCompact_localClosedBall n N).measure_lt_top
    have : IsFiniteMeasure (μ.restrict Q) := ⟨by simpa using hQ_lt⟩
    have hQ_real : μ.real Q = vol := measureReal_cosetBall n M c
    have huQ : MemLp u 2 (μ.restrict Q) :=
      hu_memLp.mono_measure (Measure.restrict_mono hQ_sub le_rfl)
    have huQ_int : IntegrableOn u Q μ := huQ.integrable one_le_two
    have hK_Q : IntegrableOn K_u (Q ×ˢ Q) (μ.prod μ) := hint.mono_set (prod_mono hQ_sub hQ_sub)
    have hosc_aesm : AEStronglyMeasurable
        (fun p : (Fin n → K) × (Fin n → K) ↦ (u p.1 - u p.2) ^ 2)
        ((μ.prod μ).restrict (Q ×ˢ Q)) := by
      rw [← Measure.prod_restrict Q Q]
      have h1 := huQ.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := μ.restrict Q) (ν := μ.restrict Q))
      have h2 := huQ.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μ.restrict Q) (ν := μ.restrict Q))
      exact (h1.sub h2).pow 2
    have hpt_prod : ∀ p ∈ Q ×ˢ Q,
        (u p.1 - u p.2) ^ 2 ≤ γ ^ ((n : ℝ) + α) * K_u p := by
      rintro ⟨x, y⟩ ⟨hxQ, hyQ⟩
      dsimp only [K_u]
      by_cases hxy : x = y
      · simp [hxy]
      · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
        have hd_pos : 0 < localSupNorm K n (x - y) := localSupNorm_pos_iff.mpr hne
        have hd_le : localSupNorm K n (x - y) ≤ γ := by
          have hsub := sub_mem_localClosedBall (K := K) (n := n) (N := M) hxQ hyQ
          simpa [sub_sub_sub_cancel_right] using hsub
        have hnα_nonneg : 0 ≤ (n : ℝ) + α := add_nonneg (Nat.cast_nonneg n) hα.le
        have hrpow_pos : 0 < (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) :=
          Real.rpow_pos_of_pos hd_pos _
        have hrpow_le : (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) ≤ γ ^ ((n : ℝ) + α) :=
          Real.rpow_le_rpow hd_pos.le hd_le hnα_nonneg
        calc (u x - u y) ^ 2
          _ = (u x - u y) ^ 2 *
                ((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) /
                  (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) := by
                rw [div_self hrpow_pos.ne', mul_one]
          _ ≤ (u x - u y) ^ 2 *
                (γ ^ ((n : ℝ) + α) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hrpow_le hrpow_pos.le) (sq_nonneg _)
          _ = γ ^ ((n : ℝ) + α) *
                ((u x - u y) ^ 2 / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) := by
                ring
    have hosc_int : IntegrableOn
        (fun p : (Fin n → K) × (Fin n → K) ↦ (u p.1 - u p.2) ^ 2)
        (Q ×ˢ Q) (μ.prod μ) := by
      refine (hK_Q.const_mul (γ ^ ((n : ℝ) + α))).mono' hosc_aesm ?_
      rw [ae_restrict_iff' (hQ_meas.prod hQ_meas)]
      exact Eventually.of_forall fun p hp ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt_prod p hp
    have hpt_x : ∀ x ∈ Q,
        (u x - ballCosetAvg K n N M u x) ^ 2 ≤
          vol⁻¹ * ∫ y in Q, (u x - u y) ^ 2 ∂μ := by
      intro x hxQ
      have havg : u x - ballCosetAvg K n N M u x =
          vol⁻¹ * ∫ y in Q, (u x - u y) ∂μ := by
        rw [ballCosetAvg_eq_on_cosetBall hMN hcN hxQ, ballCosetAvg_of_mem u hcN]
        have hconst_int : ∫ _ in Q, u x ∂μ = vol * u x := by
          rw [setIntegral_const, hQ_real, smul_eq_mul]
        have hux : u x = vol⁻¹ * ∫ _ in Q, u x ∂μ := by
          rw [hconst_int, inv_mul_cancel_left₀ hvol_pos.ne']
        conv_lhs => rw [hux]
        rw [← mul_sub, ← integral_sub (integrable_const (u x)) huQ_int]
      rw [havg]
      have hmem_diff : MemLp (fun y ↦ u x - u y) 2 (μ.restrict Q) :=
        (memLp_const (u x)).sub huQ
      have hcs := sq_setIntegral_le_measureReal_mul_setIntegral_sq hQ_lt
        (by rwa [hQ_real]) hmem_diff
      rw [hQ_real] at hcs
      calc (vol⁻¹ * ∫ y in Q, (u x - u y) ∂μ) ^ 2
        _ = vol⁻¹ ^ 2 * (∫ y in Q, (u x - u y) ∂μ) ^ 2 := by ring
        _ ≤ vol⁻¹ ^ 2 * (vol * ∫ y in Q, (u x - u y) ^ 2 ∂μ) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = vol⁻¹ * ∫ y in Q, (u x - u y) ^ 2 ∂μ := by
              field_simp [hvol_pos.ne']
    have hiter_int : IntegrableOn (fun x ↦ ∫ y in Q, (u x - u y) ^ 2 ∂μ) Q μ := by
      have hprod_int : Integrable (fun p : (Fin n → K) × (Fin n → K) ↦ (u p.1 - u p.2) ^ 2)
          ((μ.restrict Q).prod (μ.restrict Q)) := by
        rwa [Measure.prod_restrict Q Q]
      exact hprod_int.integral_prod_left
    have hstep1 : ∫ x in Q, (u x - ballCosetAvg K n N M u x) ^ 2 ∂μ ≤
        vol⁻¹ * ∫ p in Q ×ˢ Q, (u p.1 - u p.2) ^ 2 ∂(μ.prod μ) := by
      calc ∫ x in Q, (u x - ballCosetAvg K n N M u x) ^ 2 ∂μ
        _ ≤ ∫ x in Q, vol⁻¹ * (∫ y in Q, (u x - u y) ^ 2 ∂μ) ∂μ :=
              setIntegral_mono_on (hint_diff_sq.mono_set hQ_sub)
                (hiter_int.const_mul vol⁻¹) hQ_meas hpt_x
        _ = vol⁻¹ * ∫ x in Q, (∫ y in Q, (u x - u y) ^ 2 ∂μ) ∂μ :=
              integral_const_mul _ _
        _ = vol⁻¹ * ∫ p in Q ×ˢ Q, (u p.1 - u p.2) ^ 2 ∂(μ.prod μ) := by
              rw [MeasureTheory.setIntegral_prod _ hosc_int]
    have hstep2 : ∫ p in Q ×ˢ Q, (u p.1 - u p.2) ^ 2 ∂(μ.prod μ) ≤
        γ ^ ((n : ℝ) + α) * ∫ p in Q ×ˢ Q, K_u p ∂(μ.prod μ) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hosc_int (hK_Q.const_mul _) (hQ_meas.prod hQ_meas) hpt_prod
    calc ∫ x in Q, (u x - ballCosetAvg K n N M u x) ^ 2 ∂μ
      _ ≤ vol⁻¹ * (γ ^ ((n : ℝ) + α) * ∫ p in Q ×ˢ Q, K_u p ∂(μ.prod μ)) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (inv_nonneg.mpr hvol_pos.le))
      _ = (vol⁻¹ * γ ^ ((n : ℝ) + α)) * ∫ p in Q ×ˢ Q, K_u p ∂(μ.prod μ) := by ring
      _ = γ ^ α * ∫ p in Q ×ˢ Q, K_u p ∂(μ.prod μ) := by
            rw [zpow_inv_mul_zpow_rpow_eq]
  have hdisj_prod : (centers : Set (Fin n → K)).PairwiseDisjoint
      (fun c ↦ cosetBall K n M c ×ˢ cosetBall K n M c) := by
    intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro ⟨x, _⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
    exact Set.disjoint_left.mp (hdisj hc₁ hc₂ hne) hx1 hx2
  have hsum_rhs : ∑ c ∈ centers,
      ∫ p in cosetBall K n M c ×ˢ cosetBall K n M c, K_u p ∂(μ.prod μ) ≤
      ∫ p in Ω ×ˢ Ω, K_u p ∂(μ.prod μ) := by
    rw [← integral_biUnion_finset centers
      (fun c _ ↦ (measurableSet_cosetBall n M c).prod (measurableSet_cosetBall n M c))
      hdisj_prod
      (fun c hc ↦ hint.mono_set (prod_mono
        (cosetBall_subset_localClosedBall hMN (hc_mem c hc))
        (cosetBall_subset_localClosedBall hMN (hc_mem c hc))))]
    refine setIntegral_mono_set hint
      (Eventually.of_forall fun p ↦
        div_nonneg (sq_nonneg _) (Real.rpow_nonneg (localSupNorm_nonneg _) _))
      (Eventually.of_forall fun p hp ↦ ?_)
    obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.mp hp
    have hsub := cosetBall_subset_localClosedBall hMN (hc_mem c hc)
    exact ⟨hsub hpc.1, hsub hpc.2⟩
  rw [hnorm_sq, hsum_lhs]
  calc ∑ c ∈ centers, ∫ x in cosetBall K n M c, (u x - ballCosetAvg K n N M u x) ^ 2 ∂μ
    _ ≤ ∑ c ∈ centers,
          γ ^ α * ∫ p in cosetBall K n M c ×ˢ cosetBall K n M c, K_u p ∂(μ.prod μ) :=
          Finset.sum_le_sum hpiece
    _ = γ ^ α * ∑ c ∈ centers,
          ∫ p in cosetBall K n M c ×ˢ cosetBall K n M c, K_u p ∂(μ.prod μ) := by
          rw [← Finset.mul_sum]
    _ ≤ γ ^ α * ∫ p in Ω ×ˢ Ω, K_u p ∂(μ.prod μ) :=
          mul_le_mul_of_nonneg_left hsum_rhs (Real.rpow_nonneg hγ_pos.le α)

/-- Three-term projector approximation inequality (`\eqref{3-9}`):
$\lVert f - \beta \rVert_{L^2(B_N)} \le \lVert f - P_M f \rVert_{L^2(B_N)} +
\lVert P_M \beta - \beta \rVert_{L^2(B_N)} + \lVert P_M (f - \beta) \rVert_{L^2(B_N)}$. -/
theorem norm_sub_le_of_ballCosetProjector {n : ℕ} {N M : ℤ} (hMN : M ≤ N)
    (f β : Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) :
    ‖f - β‖ ≤ ‖f - ballCosetProjector K n N M hMN f‖ +
      ‖ballCosetProjector K n N M hMN β - β‖ +
      ‖ballCosetProjector K n N M hMN (f - β)‖ := by
  set P := ballCosetProjector K n N M hMN
  have hsplit : f - β = (f - P f) + (P β - β) + P (f - β) := by
    rw [map_sub]; abel
  calc ‖f - β‖
    _ = ‖(f - P f) + (P β - β) + P (f - β)‖ := by conv_lhs => rw [hsplit]
    _ ≤ ‖(f - P f) + (P β - β)‖ + ‖P (f - β)‖ := norm_add_le _ _
    _ ≤ ‖f - P f‖ + ‖P β - β‖ + ‖P (f - β)‖ :=
          add_le_add (norm_add_le _ _) le_rfl

/-- **Total boundedness in $L^2(B_N(K^n))$:** for $\alpha > 0$, any $L^2(B_N)$-bounded set
$S \subseteq L^2(B_N(K^n))$ whose elements admit representatives with uniformly bounded interior
Gagliardo energy on $B_N(K^n) \times B_N(K^n)$ is totally bounded in $L^2(B_N(K^n))$. -/
theorem totallyBounded_l2Ball_of_bdd_and_interior_gagliardo
    {n : ℕ} {N : ℤ} {α : ℝ} (hα : 0 < α)
    {S : Set (Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))}
    (hS_bdd : Bornology.IsBounded S)
    {C : ℝ}
    (hGag : ∀ f ∈ S, ∃ u : (Fin n → K) → ℝ,
      u =ᵐ[(localVecAddHaar K n).restrict (localClosedBall K n N)] f ∧
      IntegrableOn
        (fun p : (Fin n → K) × (Fin n → K) ↦
          (u p.1 - u p.2) ^ 2 / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
        (localClosedBall K n N ×ˢ localClosedBall K n N)
        ((localVecAddHaar K n).prod (localVecAddHaar K n)) ∧
      ∫ p in localClosedBall K n N ×ˢ localClosedBall K n N,
        (u p.1 - u p.2) ^ 2 / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)
        ∂((localVecAddHaar K n).prod (localVecAddHaar K n)) ≤ C) :
    TotallyBounded S := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set q : ℝ := (Nat.card 𝓀[K] : ℝ)
  have hq1 : 1 < q := by dsimp only [q]; exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqα : 1 < q ^ α := Real.one_lt_rpow hq1 hα
  set C' : ℝ := max C 1
  have hlt1 : (q ^ α)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqα
  have htend : Tendsto (fun ν : ℕ ↦ ((q ^ α)⁻¹) ^ ν * C') atTop (𝓝 (0 * C')) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).mul_const C'
  rw [ zero_mul ] at htend
  have hev_lt : ∀ᶠ ν : ℕ in atTop, ((q ^ α)⁻¹) ^ ν * C' < (ε / 2) ^ 2 :=
    (tendsto_order.mp htend).2 _ (sq_pos_of_pos (half_pos hε))
  obtain ⟨ν, hν_lt, hν_ge⟩ := (hev_lt.and (eventually_ge_atTop N.natAbs)).exists
  set M : ℤ := -(ν : ℤ)
  have hMN : M ≤ N := by
    have h1 : -(N.natAbs : ℤ) ≤ N := by rcases Int.natAbs_eq N with h | h <;> omega
    omega
  have hγ_eq : (q ^ M) ^ α = ((q ^ α)⁻¹) ^ ν := by
    rw [← Real.rpow_intCast q M, ← Real.rpow_mul hq0.le,
      ← Real.rpow_neg_one (q ^ α), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hq0.le]
    congr 1
    push_cast [M]
    ring
  set P := ballCosetProjector K n N M hMN
  obtain ⟨t₀, ht₀_fin, ht₀_cov⟩ :=
    Metric.totallyBounded_iff.mp (totallyBounded_image_ballCosetProjector hMN hS_bdd)
      (ε / 2) (half_pos hε)
  refine ⟨P '' t₀, ht₀_fin.image P, fun f hfS ↦ ?_⟩
  obtain ⟨y, hyt₀, hfy⟩ := mem_iUnion₂.mp (ht₀_cov ⟨f, hfS, rfl⟩)
  refine mem_iUnion₂.mpr ⟨P y, ⟨y, hyt₀, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  obtain ⟨u, hu_ae, hu_int, hu_le⟩ := hGag f hfS
  have hosc_sq : ‖f - P f‖ ^ 2 < (ε / 2) ^ 2 := by
    have h1 := norm_sub_ballCosetProjector_sq_le hMN hα f hu_ae hu_int
    have h2 : (q ^ M) ^ α * ∫ p in localClosedBall K n N ×ˢ localClosedBall K n N,
        (u p.1 - u p.2) ^ 2 / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)
        ∂((localVecAddHaar K n).prod (localVecAddHaar K n)) ≤ (q ^ M) ^ α * C' :=
      mul_le_mul_of_nonneg_left (hu_le.trans (le_max_left C 1))
        (Real.rpow_nonneg (zpow_pos hq0 M).le α)
    exact (h1.trans h2).trans_lt (hγ_eq ▸ hν_lt)
  have hosc : ‖f - P f‖ < ε / 2 := by
    nlinarith [norm_nonneg (f - P f), half_pos hε]
  have hidem_y : ‖P (P y) - P y‖ = 0 := by
    rw [ballCosetProjector_idem hMN y, sub_self, norm_zero]
  have hthird : ‖P (f - P y)‖ < ε / 2 := by
    have heq : P (f - P y) = P (P f - y) := by
      rw [map_sub, map_sub, ballCosetProjector_idem hMN y, ballCosetProjector_idem hMN f]
    rw [heq]
    have hy_lt : ‖P f - y‖ < ε / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hfy
    exact (norm_ballCosetProjector_le hMN (P f - y)).trans_lt hy_lt
  have h39 := norm_sub_le_of_ballCosetProjector hMN f (P y)
  linarith

/-- **Precompactness in $L^2(B_N(K^n))$:** under the hypotheses of
`totallyBounded_l2Ball_of_bdd_and_interior_gagliardo`, the closure of $S$ in $L^2(B_N(K^n))$ is
compact. -/
theorem isCompact_closure_l2Ball_of_bdd_and_interior_gagliardo
    {n : ℕ} {N : ℤ} {α : ℝ} (hα : 0 < α)
    {S : Set (Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))}
    (hS_bdd : Bornology.IsBounded S)
    {C : ℝ}
    (hGag : ∀ f ∈ S, ∃ u : (Fin n → K) → ℝ,
      u =ᵐ[(localVecAddHaar K n).restrict (localClosedBall K n N)] f ∧
      IntegrableOn
        (fun p : (Fin n → K) × (Fin n → K) ↦
          (u p.1 - u p.2) ^ 2 / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
        (localClosedBall K n N ×ˢ localClosedBall K n N)
        ((localVecAddHaar K n).prod (localVecAddHaar K n)) ∧
      ∫ p in localClosedBall K n N ×ˢ localClosedBall K n N,
        (u p.1 - u p.2) ^ 2 / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)
        ∂((localVecAddHaar K n).prod (localVecAddHaar K n)) ≤ C) :
    IsCompact (closure S) :=
  (totallyBounded_l2Ball_of_bdd_and_interior_gagliardo hα hS_bdd hGag)
    |>.closure.isCompact_of_isClosed isClosed_closure

private lemma integrableOn_interior_gagliardo_rep {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}
    (u : FractionalSobolevSpace K n α N ρ) :
    IntegrableOn
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (FractionalSobolevSpace.rep u p.1 - FractionalSobolevSpace.rep u p.2) ^ 2 /
          (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
      (localClosedBall K n N ×ˢ localClosedBall K n N)
      ((localVecAddHaar K n).prod (localVecAddHaar K n)) := by
  have hoff : IntegrableOn
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (FractionalSobolevSpace.rep u p.1 - FractionalSobolevSpace.rep u p.2) ^ 2 /
          (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
      (offComplDomain n (localClosedBall K n N))
      ((localVecAddHaar K n).prod (localVecAddHaar K n)) := by
    refine (FractionalSobolevSpace.rep_mem u).memLp_offCompl.integrable_sq.congr
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [div_pow]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (localSupNorm_nonneg _)]
    congr 1; push_cast; ring
  exact hoff.mono_set prod_subset_offComplDomain_left

private lemma isBounded_toL2Ball_image {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}
    {F : Set (FractionalSobolevSpace K n α N ρ)} (hF : Bornology.IsBounded F) :
    Bornology.IsBounded (FractionalSobolevSpace.toL2Ball '' F) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hF
  rw [isBounded_iff_forall_norm_le]
  refine ⟨R, fun f hf ↦ ?_⟩
  obtain ⟨u, huF, rfl⟩ := hf
  exact (FractionalSobolevSpace.norm_toL2Ball_le u).trans (hR u huF)

/-- **Proposition 3.2 (second `\label{prop1}`, `\eqref{3-5}`):** for $\alpha > 0$, any bounded
subset $F \subseteq H^\alpha_{B_N(K^n), 0}$ satisfying the uniform interior Gagliardo energy bound
`\eqref{3-5}` has compact closure in $L^2(B_N(K^n))$. -/
theorem isCompact_closure_toL2Ball_image_of_bdd_gagliardo
    {n : ℕ} {N : ℤ} {α : ℝ} (hα : 0 < α)
    {F : Set (FractionalSobolevSpace K n α N 0)}
    (hF : Bornology.IsBounded F)
    (hGag : ∃ C : ℝ, ∀ u ∈ F,
      ∫ p in localClosedBall K n N ×ˢ localClosedBall K n N,
        (FractionalSobolevSpace.rep u p.1 - FractionalSobolevSpace.rep u p.2) ^ 2 /
          (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)
        ∂((localVecAddHaar K n).prod (localVecAddHaar K n)) ≤ C) :
    IsCompact (closure (FractionalSobolevSpace.toL2Ball '' F)) := by
  obtain ⟨C, hC⟩ := hGag
  refine isCompact_closure_l2Ball_of_bdd_and_interior_gagliardo hα
    (isBounded_toL2Ball_image hF) (C := C) fun f hf ↦ ?_
  obtain ⟨u, huF, rfl⟩ := hf
  exact ⟨FractionalSobolevSpace.rep u,
    (FractionalSobolevSpace.toL2Ball_apply_ae_eq u).symm,
    integrableOn_interior_gagliardo_rep u, hC u huF⟩

/-- **Precompactness of bounded subsets of $H^\alpha_{B_N(K^n), \rho}$ in $L^2(B_N(K^n))$:**
for $\alpha > 0$ and any weight $\rho : K^n \to \mathbb{R}$, every bounded subset
$F \subseteq H^\alpha_{B_N(K^n), \rho}$ has compact closure under restriction to $L^2(B_N(K^n))$,
since the interior Gagliardo energy is automatically dominated by
$\lVert u \rVert_{H^\alpha_{B_N, \rho}}^2$. -/
theorem isCompact_closure_toL2Ball_image
    {n : ℕ} {N : ℤ} {α : ℝ} (hα : 0 < α) {ρ : (Fin n → K) → ℝ}
    {F : Set (FractionalSobolevSpace K n α N ρ)}
    (hF : Bornology.IsBounded F) :
    IsCompact (closure (FractionalSobolevSpace.toL2Ball '' F)) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hF
  set R' : ℝ := max R 0
  refine isCompact_closure_l2Ball_of_bdd_and_interior_gagliardo hα
    (isBounded_toL2Ball_image hF) (C := R' ^ 2) fun f hf ↦ ?_
  obtain ⟨u, huF, rfl⟩ := hf
  refine ⟨FractionalSobolevSpace.rep u,
    (FractionalSobolevSpace.toL2Ball_apply_ae_eq u).symm,
    integrableOn_interior_gagliardo_rep u, ?_⟩
  have hu_le : ‖u‖ ≤ R' := (hR u huF).trans (le_max_left R 0)
  exact (FractionalSobolevSpace.interior_gagliardoEnergy_rep_le_norm_sq u).trans
    (pow_le_pow_left₀ (norm_nonneg u) hu_le 2)

/-- **Compactness of the fractional Sobolev restriction operator:** for $\alpha > 0$ and any
weight $\rho : K^n \to \mathbb{R}$, the continuous linear restriction map
`FractionalSobolevSpace.toL2BallCLM` $: H^\alpha_{B_N(K^n), \rho} \to_L L^2(B_N(K^n))$ is a
compact operator. -/
theorem isCompactOperator_toL2BallCLM
    {n : ℕ} {N : ℤ} {α : ℝ} (hα : 0 < α) (ρ : (Fin n → K) → ℝ) :
    IsCompactOperator
      (FractionalSobolevSpace.toL2BallCLM (K := K) (n := n) (α := α) (N := N) (ρ := ρ)) := by
  change IsCompactOperator ⇑(FractionalSobolevSpace.toL2BallCLM
    (K := K) (n := n) (α := α) (N := N) (ρ := ρ)).toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one]
  have himg : ⇑(FractionalSobolevSpace.toL2BallCLM
      (K := K) (n := n) (α := α) (N := N) (ρ := ρ)).toLinearMap '' Metric.closedBall 0 1 =
      FractionalSobolevSpace.toL2Ball (K := K) (n := n) (α := α) (N := N) (ρ := ρ) ''
        Metric.closedBall 0 1 := by
    ext f; simp
  rw [himg]
  exact isCompact_closure_toL2Ball_image hα Metric.isBounded_closedBall

end OscillationAndCompactness

end Papers.arxiv_2508_20548
