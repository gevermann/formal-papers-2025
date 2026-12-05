module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu S. Dey, Frédéric Meunier, Diego
   Moran Ramirez, "Geoffrion's theorem beyond finiteness and rationality", arXiv:2510.10966,
   https://arxiv.org/abs/2510.10966. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10966.Defs
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Klee's Extreme-Point Theorem and Local Polyhedrality in Dimension ≤ 2 (`arXiv:2510.10966`)

This module proves Klee's theorem that every extreme point of the closed convex hull of a closed
subset $X \subseteq \mathbb{R}^n$ lies in $X$, deduces that $\overline{\mathrm{conv}}(X)$ is
locally polyhedral whenever $X \subseteq \mathbb{Z}^n$ with $n \le 2$, and verifies the parabolic
example $\{(x_1, x_2) \in \mathbb{Z}^2 \mid x_1^2 \le x_2\}$ whose closed convex hull is locally
polyhedral even though the set itself is not of the form $P \cap \mathbb{Z}^2$ for any polyhedron
$P$. All proofs use only the standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_10966.extremePoints_closure_convexHull_subset`:
  Klee's theorem $\mathrm{ext}(\overline{\mathrm{conv}}(X)) \subseteq X$ for closed
  $X \subseteq \mathbb{R}^n$.
- `Papers.arxiv_2510_10966.isLocallyPolyhedral_closure_convexHull_of_dim_two`,
  `Papers.arxiv_2510_10966.isLocallyPolyhedral_closure_convexHull_of_le_two`:
  local polyhedrality of $\overline{\mathrm{conv}}(X)$ for any $X \subseteq \mathbb{Z}^n$ with
  $n = 2$ or $n \le 2$.
- `Papers.arxiv_2510_10966.parabolicIntSet`,
  `Papers.arxiv_2510_10966.isLocallyPolyhedral_closure_convexHull_parabolicIntSet`,
  `Papers.arxiv_2510_10966.parabolicIntSet_ne_polyhedron_inter_intPoints`:
  the planar integer parabola is locally polyhedral after taking closed convex hull, yet not the
  integer points of any polyhedron.

## Source correspondence

- Klee's theorem (cited in `main.tex:359`):
  `Papers.arxiv_2510_10966.extremePoints_closure_convexHull_subset`.
- Lemma 2.2 (`\label{lem:local2}`, `main.tex:352-360`):
  `Papers.arxiv_2510_10966.isLocallyPolyhedral_closure_convexHull_of_dim_two`,
  `Papers.arxiv_2510_10966.isLocallyPolyhedral_closure_convexHull_of_le_two`.
- Parabolic non-polyhedral example (`main.tex:278-279`):
  `Papers.arxiv_2510_10966.parabolicIntSet`,
  `Papers.arxiv_2510_10966.isLocallyPolyhedral_closure_convexHull_parabolicIntSet`,
  `Papers.arxiv_2510_10966.parabolicIntSet_ne_polyhedron_inter_intPoints`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10966

open Filter Matrix Set Topology

section Klee

private lemma tendsto_sum_finset {ι β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℕ → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If an extreme point `p` of a convex set `K` is written as a finite convex combination of
points of `K`, every point carrying strictly positive weight equals `p`. -/
private lemma eq_of_mem_extremePoints_of_finset_sum
    {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} {s : Finset ι}
    {K : Set E} (hK : Convex ℝ K) {p : E} (hp : p ∈ K.extremePoints ℝ)
    {c : ι → ℝ} {y : ι → E} (hc : ∀ j ∈ s, 0 ≤ c j) (hsum : ∑ j ∈ s, c j = 1)
    (hy : ∀ j ∈ s, y j ∈ K) (heq : ∑ j ∈ s, c j • y j = p)
    {j₀ : ι} (hj₀ : j₀ ∈ s) (hc₀ : 0 < c j₀) : y j₀ = p := by
  classical
  by_contra hne
  let t : Finset ι := s.filter (fun j ↦ y j ≠ p)
  have hts : t ⊆ s := Finset.filter_subset _ _
  set S : ℝ := ∑ j ∈ t, c j
  have hSpos : 0 < S := lt_of_lt_of_le hc₀ (Finset.single_le_sum
    (fun j hj ↦ hc j (hts hj)) (Finset.mem_filter.mpr ⟨hj₀, hne⟩))
  have hsdiff_eq : ∑ j ∈ s \ t, c j • y j = (∑ j ∈ s \ t, c j) • p := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hyp : y j = p := by
      by_contra h
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, h⟩)
    rw [hyp]
  have hSp : S • p = ∑ j ∈ t, c j • y j := by
    have h1 : (∑ j ∈ s \ t, c j) • p + ∑ j ∈ t, c j • y j = (∑ j ∈ s \ t, c j) • p + S • p := by
      calc (∑ j ∈ s \ t, c j) • p + ∑ j ∈ t, c j • y j
          = ∑ j ∈ s \ t, c j • y j + ∑ j ∈ t, c j • y j := by rw [← hsdiff_eq]
        _ = p := by rw [Finset.sum_sdiff hts, heq]
        _ = (∑ j ∈ s \ t, c j + S) • p := by rw [Finset.sum_sdiff hts, hsum, one_smul]
        _ = (∑ j ∈ s \ t, c j) • p + S • p := add_smul _ _ _
    exact (add_left_cancel h1).symm
  have hp_comb : ∑ j ∈ t, (c j / S) • y j = p := by
    have : ∑ j ∈ t, (c j / S) • y j = S⁻¹ • ∑ j ∈ t, c j • y j := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_inv_mul, mul_smul]
    rw [this, ← hSp, inv_smul_smul₀ hSpos.ne']
  have hmem : ∑ j ∈ t, (c j / S) • y j ∈ K \ {p} :=
    (hK.mem_extremePoints_iff_convex_sdiff.mp hp).2.sum_mem
      (fun j hj ↦ div_nonneg (hc j (hts hj)) hSpos.le)
      (by rw [← Finset.sum_div, div_self hSpos.ne'])
      (fun j hj ↦ ⟨hy j (hts hj), (Finset.mem_filter.mp hj).2⟩)
  rw [hp_comb] at hmem; exact hmem.2 rfl

/-- Carathéodory representation with fixed index type `Fin (n + 1)` in `Fin n → ℝ`. -/
private lemma mem_convexHull_exists_fin_succ {n : ℕ} {X : Set (Fin n → ℝ)} {y : Fin n → ℝ}
    (hy : y ∈ convexHull ℝ X) :
    ∃ (w : Fin (n + 1) → ℝ) (x : Fin (n + 1) → Fin n → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, x j ∈ X) ∧ (∑ j, w j • x j = y) := by
  classical
  rw [convexHull_eq_union] at hy; simp only [mem_iUnion] at hy
  rcases hy with ⟨t, htX, haff, hyt⟩
  rw [Finset.convexHull_eq] at hyt; rcases hyt with ⟨w₀, hw₀, hsum₀, hcm⟩
  have ht_ne : t.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hsum₀
  rcases ht_ne with ⟨x₀, hx₀⟩
  have hcard : t.card ≤ n + 1 := by
    have h2 : Module.finrank ℝ (vectorSpan ℝ (range ((↑) : t → Fin n → ℝ))) ≤
        Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
    simpa [Fintype.card_coe, Module.finrank_fin_fun] using
      haff.card_le_finrank_succ.trans (Nat.add_le_add_right h2 1)
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let w : Fin (n + 1) → ℝ := fun j ↦ if h : j.1 < t.card then w₀ (e ⟨j.1, h⟩).1 else 0
  let x : Fin (n + 1) → Fin n → ℝ := fun j ↦ if h : j.1 < t.card then (e ⟨j.1, h⟩).1 else x₀
  have hsum_eq : ∀ {E : Type} [AddCommMonoid E] (F : ℝ → (Fin n → ℝ) → E),
      (∀ z, F 0 z = 0) → ∑ j : Fin (n + 1), F (w j) (x j) = ∑ u ∈ t, F (w₀ u) u := by
    intro E _ F hF0
    let s : Finset (Fin (n + 1)) := Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < t.card)
    have hsub : ∑ j : Fin (n + 1), F (w j) (x j) = ∑ j ∈ s, F (w j) (x j) := by
      symm; refine Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ ?_
      have hnot : ¬ j.1 < t.card := by simpa [s] using hj
      simp [w, hnot, hF0]
    rw [hsub]
    have hbij : ∑ j ∈ s, F (w j) (x j) = ∑ u : t, F (w₀ u.1) u.1 := by
      refine Finset.sum_nbij (fun j ↦ if h : j.1 < t.card then e ⟨j.1, h⟩ else ⟨x₀, hx₀⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ hj₁ j₂ hj₂ heq
        have h₁ : j₁.1 < t.card := (Finset.mem_filter.mp hj₁).2
        have h₂ : j₂.1 < t.card := (Finset.mem_filter.mp hj₂).2
        simp only [h₁, h₂, ↓reduceDIte] at heq
        exact Fin.ext (by simpa using congrArg Fin.val (e.injective heq))
      · intro u _; let k : Fin t.card := e.symm u
        exact ⟨⟨k.1, lt_of_lt_of_le k.2 hcard⟩, by simp [s, k.2], by simp [k.2, k]⟩
      · intro j hj; simp [w, x, (Finset.mem_filter.mp hj).2]
    rw [hbij, Finset.univ_eq_attach, Finset.sum_attach t (fun u ↦ F (w₀ u) u)]
  refine ⟨w, x, fun j ↦ ?_, (hsum_eq (fun r _ ↦ r) (fun _ ↦ rfl)).trans hsum₀, fun j ↦ ?_, ?_⟩
  · dsimp [w]; split_ifs with h; · exact hw₀ _ (e ⟨j.1, h⟩).2
    · exact le_rfl
  · dsimp [x]; split_ifs with h; · exact htX (e ⟨j.1, h⟩).2
    · exact htX hx₀
  · rw [show ∑ j : Fin (n + 1), w j • x j = ∑ u ∈ t, w₀ u • u from
      hsum_eq (fun r z ↦ r • z) (fun _ ↦ zero_smul ℝ _)]
    simpa [Finset.centerMass, hsum₀] using hcm

/-- From a sequence of real numbers not tending to `+∞`, extract a bounded strictly increasing
subsequence. -/
private lemma exists_subseq_bdd_of_not_tendsto_atTop {f : ℕ → ℝ}
    (hf : ¬ Tendsto f atTop atTop) :
    ∃ (R : ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ k, f (ψ k) ≤ R := by
  rw [tendsto_atTop_atTop] at hf
  push Not at hf
  rcases hf with ⟨R, hR⟩
  choose g hg_ge hg_lt using hR
  let ψ : ℕ → ℕ := Nat.rec (g 0) (fun _ prev ↦ g (prev + 1))
  have hmono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hg_ge (ψ k + 1))
  refine ⟨R, ψ, hmono, fun k ↦ ?_⟩
  cases k with
  | zero => exact (hg_lt 0).le
  | succ k => exact (hg_lt (ψ k + 1)).le

/-- Single-coordinate subsequence dichotomy: either a sequence `(z m, c m)` has a convergent
subsequence, or `‖z m - p‖ → ∞` and the normalized directions converge to a unit vector. -/
private lemma exists_subseq_dichotomy {n : ℕ} (p : Fin n → ℝ)
    (z : ℕ → Fin n → ℝ) (c : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ m, δ ≤ ‖z m - p‖) (hc : ∀ m, c m ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((∃ (a : Fin n → ℝ) (lam : ℝ),
          Tendsto (fun k ↦ z (ψ k)) atTop (𝓝 a) ∧
          Tendsto (fun k ↦ c (ψ k)) atTop (𝓝 lam)) ∨
        (∃ v : Fin n → ℝ, ‖v‖ = 1 ∧
          Tendsto (fun k ↦ ‖z (ψ k) - p‖) atTop atTop ∧
          Tendsto (fun k ↦ ‖z (ψ k) - p‖⁻¹ • (z (ψ k) - p)) atTop (𝓝 v))) := by
  by_cases hinf : Tendsto (fun m ↦ ‖z m - p‖) atTop atTop
  · let u : ℕ → Fin n → ℝ := fun m ↦ ‖z m - p‖⁻¹ • (z m - p)
    have hu : ∀ m, u m ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      intro m
      have hpos : 0 < ‖z m - p‖ := lt_of_lt_of_le hδ (hz m)
      simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    rcases (isCompact_sphere (0 : Fin n → ℝ) 1).tendsto_subseq hu with ⟨v, hv, ψ, hψ, hlim⟩
    exact ⟨ψ, hψ, Or.inr ⟨v, by simpa using hv, hinf.comp hψ.tendsto_atTop, hlim⟩⟩
  · rcases exists_subseq_bdd_of_not_tendsto_atTop hinf with ⟨R, ψ₁, hψ₁, hR⟩
    have hmem : ∀ k, (z (ψ₁ k), c (ψ₁ k)) ∈ Metric.closedBall p R ×ˢ Set.Icc (0 : ℝ) 1 :=
      fun k ↦ ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hR k, hc (ψ₁ k)⟩
    rcases ((isCompact_closedBall p R).prod isCompact_Icc).tendsto_subseq hmem with
      ⟨⟨a, lam⟩, _, ψ₂, hψ₂, hlim⟩
    exact ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂,
      Or.inl ⟨a, lam, (continuous_fst.tendsto _).comp hlim, (continuous_snd.tendsto _).comp hlim⟩⟩

/-- Simultaneous subsequence dichotomy over a finite set of coordinates. -/
private lemma exists_subseq_dichotomy_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    (p : Fin n → ℝ) (x : ℕ → ι → Fin n → ℝ) (w : ℕ → ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ m j, δ ≤ ‖x m j - p‖) (hw : ∀ m j, w m j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ j ∈ s,
        (∃ (a : Fin n → ℝ) (lam : ℝ),
            Tendsto (fun k ↦ x (φ k) j) atTop (𝓝 a) ∧
            Tendsto (fun k ↦ w (φ k) j) atTop (𝓝 lam)) ∨
          (∃ v : Fin n → ℝ, ‖v‖ = 1 ∧
            Tendsto (fun k ↦ ‖x (φ k) j - p‖) atTop atTop ∧
            Tendsto (fun k ↦ ‖x (φ k) j - p‖⁻¹ • (x (φ k) j - p)) atTop (𝓝 v)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, fun _ hj ↦ False.elim (Finset.notMem_empty _ hj)⟩
  | @insert j₀ t hj₀ ih =>
    rcases ih with ⟨φ₁, hφ₁, ht⟩
    rcases exists_subseq_dichotomy p (fun k ↦ x (φ₁ k) j₀) (fun k ↦ w (φ₁ k) j₀)
      hδ (fun k ↦ hx (φ₁ k) j₀) (fun k ↦ hw (φ₁ k) j₀) with ⟨ψ, hψ, hj₀'⟩
    refine ⟨φ₁ ∘ ψ, hφ₁.comp hψ, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjt
    · exact hj₀'
    · rcases ht j hjt with ⟨a, lam, ha, hlam⟩ | ⟨v, hv, hinf, hlim⟩
      · exact Or.inl ⟨a, lam, ha.comp hψ.tendsto_atTop, hlam.comp hψ.tendsto_atTop⟩
      · exact Or.inr ⟨v, hv, hinf.comp hψ.tendsto_atTop, hlim.comp hψ.tendsto_atTop⟩

/-- Ray membership lemma: if `p ∈ K`, `K` is closed and convex, and `z k ∈ K` with
`‖z k - p‖ → ∞` and normalized directions converging to `v`, then `p + t • v ∈ K` for all
`t ≥ 0`. -/
private lemma add_smul_mem_of_tendsto_unit_dir {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKc : IsClosed K) (hK : Convex ℝ K) {p v : Fin n → ℝ} (hp : p ∈ K)
    {z : ℕ → Fin n → ℝ} (hz : ∀ k, z k ∈ K)
    (hinf : Tendsto (fun k ↦ ‖z k - p‖) atTop atTop)
    (hdir : Tendsto (fun k ↦ ‖z k - p‖⁻¹ • (z k - p)) atTop (𝓝 v))
    {t : ℝ} (ht : 0 ≤ t) : p + t • v ∈ K := by
  have hlim : Tendsto (fun k ↦ p + t • (‖z k - p‖⁻¹ • (z k - p))) atTop (𝓝 (p + t • v)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.smul hdir)
  refine hKc.mem_of_tendsto hlim ?_
  filter_upwards [hinf.eventually_ge_atTop (max t 1)] with k hk
  have hpos : 0 < ‖z k - p‖ := lt_of_lt_of_le zero_lt_one ((le_max_right t 1).trans hk)
  let α : ℝ := t / ‖z k - p‖
  have hα1 : α ≤ 1 := (div_le_one hpos).mpr ((le_max_left t 1).trans hk)
  have hcomb : (1 - α) • p + α • z k ∈ K :=
    hK hp (hz k) (sub_nonneg.mpr hα1) (div_nonneg ht hpos.le) (sub_add_cancel 1 α)
  have heq : (1 - α) • p + α • z k = p + t • (‖z k - p‖⁻¹ • (z k - p)) := by
    rw [sub_smul, one_smul, smul_smul, ← div_eq_mul_inv]
    change p - α • p + α • z k = p + α • (z k - p)
    rw [smul_sub]; abel
  rwa [← heq]

/-- From a sequence of functions valued in `[0, M]` on a finite set `U`, extract a strictly
increasing subsequence converging coordinatewise on `U` to a nonnegative limit. -/
private lemma exists_subseq_finset_Icc {ι : Type*} (U : Finset ι) {M : ℝ}
    (f : ℕ → ι → ℝ) (hf : ∀ k, ∀ j ∈ U, f k j ∈ Set.Icc (0 : ℝ) M) :
    ∃ (g : ι → ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧
      (∀ j ∈ U, 0 ≤ g j) ∧ (∀ j ∈ U, Tendsto (fun k ↦ f (ψ k) j) atTop (𝓝 (g j))) := by
  classical
  have hmem : ∀ k, (fun j : U ↦ f k j.1) ∈ Set.pi Set.univ (fun _ : U ↦ Set.Icc (0 : ℝ) M) :=
    fun k j _ ↦ hf k j.1 j.2
  rcases (isCompact_univ_pi fun _ : U ↦ isCompact_Icc).tendsto_subseq hmem with
    ⟨g₀, hg₀_mem, ψ, hψ, hg₀_lim⟩
  refine ⟨fun j ↦ if h : j ∈ U then g₀ ⟨j, h⟩ else 0, ψ, hψ, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · simpa [hj] using (hg₀_mem ⟨j, hj⟩ (Set.mem_univ _)).1
  · simp only [hj, ↓reduceDIte]
    exact ((continuous_apply (⟨j, hj⟩ : U)).tendsto g₀).comp hg₀_lim

private lemma exists_pos_of_sum_eq_one {ι : Type*} {s : Finset ι} {c : ι → ℝ}
    (hsum : ∑ j ∈ s, c j = 1) : ∃ j₀ ∈ s, 0 < c j₀ := by
  by_contra h; push Not at h
  have hle : ∑ j ∈ s, c j ≤ 0 := Finset.sum_nonpos h; linarith

/-- Klee's theorem: every extreme point of the closed convex hull of a closed subset
$X \subseteq \mathbb{R}^n$ belongs to $X$. -/
theorem extremePoints_closure_convexHull_subset {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsClosed X) :
    Set.extremePoints ℝ (closure (convexHull ℝ X)) ⊆ X := by
  classical
  intro p hp
  by_contra hpX
  set K : Set (Fin n → ℝ) := closure (convexHull ℝ X)
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ X).closure
  have hXK : X ⊆ K := (subset_convexHull ℝ X).trans subset_closure
  have hpK : p ∈ K := extremePoints_subset hp
  rcases Metric.isOpen_iff.mp hX.isOpen_compl p hpX with ⟨δ, hδ, hball⟩
  have hdist : ∀ x ∈ X, δ ≤ ‖x - p‖ := fun x hx ↦ by
    by_contra hlt; push Not at hlt
    exact hball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt) hx
  rcases mem_closure_iff_seq_limit.mp hpK with ⟨pSeq, hpSeq_mem, hpSeq_lim⟩
  choose w x hw_nn hw_sum hxX hrep using fun m ↦ mem_convexHull_exists_fin_succ (hpSeq_mem m)
  have hw_Icc : ∀ m j, w m j ∈ Set.Icc (0 : ℝ) 1 := fun m j ↦
    ⟨hw_nn m j, by rw [← hw_sum m]; exact Finset.single_le_sum (fun i _ ↦ hw_nn m i) (by simp)⟩
  rcases exists_subseq_dichotomy_finset (Finset.univ : Finset (Fin (n + 1))) p x w hδ
    (fun m j ↦ hdist _ (hxX m j)) hw_Icc with ⟨φ, hφ, hdich⟩
  let P : Fin (n + 1) → Prop := fun j ↦
    ∃ (a : Fin n → ℝ) (lam : ℝ),
      Tendsto (fun k ↦ x (φ k) j) atTop (𝓝 a) ∧ Tendsto (fun k ↦ w (φ k) j) atTop (𝓝 lam)
  let B : Finset (Fin (n + 1)) := Finset.univ.filter P
  let U : Finset (Fin (n + 1)) := Finset.univ \ B
  have hBU_disj : Disjoint B U := Finset.disjoint_sdiff
  have hBU_union : B ∪ U = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ B)
  have hB_ex : ∀ j, j ∈ B → P j := fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hU_ex : ∀ j, j ∈ U → ∃ v : Fin n → ℝ, ‖v‖ = 1 ∧
      Tendsto (fun k ↦ ‖x (φ k) j - p‖) atTop atTop ∧
      Tendsto (fun k ↦ ‖x (φ k) j - p‖⁻¹ • (x (φ k) j - p)) atTop (𝓝 v) := fun j hj ↦ by
    rcases hdich j (Finset.mem_univ j) with h1 | h2
    · exact False.elim ((Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩))
    · exact h2
  let a : Fin (n + 1) → Fin n → ℝ := fun j ↦ if h : j ∈ B then (hB_ex j h).choose else p
  let lam : Fin (n + 1) → ℝ := fun j ↦ if h : j ∈ B then (hB_ex j h).choose_spec.choose else 0
  let v : Fin (n + 1) → Fin n → ℝ := fun j ↦ if h : j ∈ U then (hU_ex j h).choose else 0
  have ha_lim : ∀ j ∈ B, Tendsto (fun k ↦ x (φ k) j) atTop (𝓝 (a j)) := fun j hj ↦ by
    simpa [a, hj] using (hB_ex j hj).choose_spec.choose_spec.1
  have hlam_lim : ∀ j ∈ B, Tendsto (fun k ↦ w (φ k) j) atTop (𝓝 (lam j)) := fun j hj ↦ by
    simpa [lam, hj] using (hB_ex j hj).choose_spec.choose_spec.2
  have ha_mem : ∀ j ∈ B, a j ∈ X := fun j hj ↦
    hX.mem_of_tendsto (ha_lim j hj) (Eventually.of_forall fun k ↦ hxX (φ k) j)
  have hlam_nn : ∀ j ∈ B, 0 ≤ lam j := fun j hj ↦
    ge_of_tendsto' (hlam_lim j hj) (fun k ↦ hw_nn (φ k) j)
  have hv_norm : ∀ j ∈ U, ‖v j‖ = 1 := fun j hj ↦ by
    simpa [v, hj] using (hU_ex j hj).choose_spec.1
  have hU_inf : ∀ j ∈ U, Tendsto (fun k ↦ ‖x (φ k) j - p‖) atTop atTop := fun j hj ↦ by
    simpa [v, hj] using (hU_ex j hj).choose_spec.2.1
  have hU_dir : ∀ j ∈ U,
      Tendsto (fun k ↦ ‖x (φ k) j - p‖⁻¹ • (x (φ k) j - p)) atTop (𝓝 (v j)) := fun j hj ↦ by
    simpa [v, hj] using (hU_ex j hj).choose_spec.2.2
  have hray : ∀ j ∈ U, ∀ t : ℝ, 0 ≤ t → p + t • v j ∈ K := fun j hj t ht ↦
    add_smul_mem_of_tendsto_unit_dir isClosed_closure hK_conv hpK
      (fun k ↦ hXK (hxX (φ k) j)) (hU_inf j hj) (hU_dir j hj) ht
  let r : ℕ → Fin (n + 1) → ℝ := fun k j ↦ w (φ k) j * ‖x (φ k) j - p‖
  let R : ℕ → ℝ := fun k ↦ ∑ j ∈ U, r k j
  have hr_nn : ∀ k j, 0 ≤ r k j := fun k j ↦ mul_nonneg (hw_nn (φ k) j) (norm_nonneg _)
  have hsub_rep : ∀ k, pSeq (φ k) - p =
      ∑ j ∈ B, w (φ k) j • (x (φ k) j - p) +
        ∑ j ∈ U, r k j • (‖x (φ k) j - p‖⁻¹ • (x (φ k) j - p)) := fun k ↦ by
    have h1 : pSeq (φ k) - p = ∑ j : Fin (n + 1), w (φ k) j • (x (φ k) j - p) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, hrep]
    rw [h1, ← hBU_union, Finset.sum_union hBU_disj]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpos : 0 < ‖x (φ k) j - p‖ := lt_of_lt_of_le hδ (hdist _ (hxX (φ k) j))
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
  by_cases hRinf : Tendsto R atTop atTop
  · rcases eventually_atTop.mp (hRinf.eventually_ge_atTop 1) with ⟨N₀, hN₀⟩
    let ψ₁ : ℕ → ℕ := fun k ↦ k + N₀
    have hψ₁ : StrictMono ψ₁ := fun _ _ h ↦ Nat.add_lt_add_right h N₀
    have hRpos : ∀ k, 0 < R (ψ₁ k) := fun k ↦
      lt_of_lt_of_le zero_lt_one (hN₀ (k + N₀) (Nat.le_add_left N₀ k))
    rcases exists_subseq_finset_Icc U (fun k j ↦ r (ψ₁ k) j / R (ψ₁ k)) (fun k j hj ↦
      ⟨div_nonneg (hr_nn (ψ₁ k) j) (hRpos k).le,
        (div_le_one (hRpos k)).mpr (Finset.single_le_sum (fun i _ ↦ hr_nn (ψ₁ k) i) hj)⟩)
      with ⟨α, ψ₂, hψ₂, hα_nn, hα_lim⟩
    let ψ : ℕ → ℕ := ψ₁ ∘ ψ₂
    have hψ : StrictMono ψ := hψ₁.comp hψ₂
    have hα_sum : ∑ j ∈ U, α j = 1 := by
      have hlim1 := tendsto_sum_finset U hα_lim
      have hconst : (fun k ↦ ∑ j ∈ U, r (ψ₁ (ψ₂ k)) j / R (ψ₁ (ψ₂ k))) = fun _ ↦ (1 : ℝ) := by
        ext k; rw [← Finset.sum_div]; exact div_self (hRpos (ψ₂ k)).ne'
      rw [hconst] at hlim1
      exact tendsto_nhds_unique hlim1 tendsto_const_nhds
    have hRinv_lim : Tendsto (fun k ↦ (R (ψ k))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (hRinf.comp hψ.tendsto_atTop)
    have hlhs_lim : Tendsto (fun k ↦ (R (ψ k))⁻¹ • (pSeq (φ (ψ k)) - p)) atTop (𝓝 0) := by
      have hsub0 : Tendsto (fun k ↦ pSeq (φ (ψ k)) - p) atTop (𝓝 0) := by
        simpa using (hpSeq_lim.comp (hφ.comp hψ).tendsto_atTop).sub (tendsto_const_nhds (x := p))
      simpa using hRinv_lim.smul hsub0
    have hB_lim : Tendsto (fun k ↦ (R (ψ k))⁻¹ • ∑ j ∈ B, w (φ (ψ k)) j • (x (φ (ψ k)) j - p))
        atTop (𝓝 0) := by
      have hsumB := tendsto_sum_finset B fun j hj ↦
        ((hlam_lim j hj).comp hψ.tendsto_atTop).smul
          (((ha_lim j hj).comp hψ.tendsto_atTop).sub (tendsto_const_nhds (x := p)))
      simpa using hRinv_lim.smul hsumB
    have hU_lim : Tendsto (fun k ↦ (R (ψ k))⁻¹ •
        ∑ j ∈ U, r (ψ k) j • (‖x (φ (ψ k)) j - p‖⁻¹ • (x (φ (ψ k)) j - p))) atTop
        (𝓝 (∑ j ∈ U, α j • v j)) := by
      have heq : (fun k ↦ (R (ψ k))⁻¹ •
          ∑ j ∈ U, r (ψ k) j • (‖x (φ (ψ k)) j - p‖⁻¹ • (x (φ (ψ k)) j - p))) =
          fun k ↦ ∑ j ∈ U, (r (ψ k) j / R (ψ k)) •
            (‖x (φ (ψ k)) j - p‖⁻¹ • (x (φ (ψ k)) j - p)) := by
        funext k; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, div_eq_inv_mul]
      rw [heq]
      exact tendsto_sum_finset U fun j hj ↦
        (hα_lim j hj).smul ((hU_dir j hj).comp hψ.tendsto_atTop)
    have hrhs_lim : Tendsto (fun k ↦ (R (ψ k))⁻¹ • (pSeq (φ (ψ k)) - p)) atTop
        (𝓝 (∑ j ∈ U, α j • v j)) := by
      have heq : (fun k ↦ (R (ψ k))⁻¹ • (pSeq (φ (ψ k)) - p)) =
          fun k ↦ (R (ψ k))⁻¹ • ∑ j ∈ B, w (φ (ψ k)) j • (x (φ (ψ k)) j - p) +
            (R (ψ k))⁻¹ •
              ∑ j ∈ U, r (ψ k) j • (‖x (φ (ψ k)) j - p‖⁻¹ • (x (φ (ψ k)) j - p)) :=
        funext fun k ↦ by rw [hsub_rep (ψ k), smul_add]
      rw [heq]; simpa using hB_lim.add hU_lim
    have hp_comb : ∑ j ∈ U, α j • (p + v j) = p := by
      have hαv_zero : ∑ j ∈ U, α j • v j = 0 := tendsto_nhds_unique hrhs_lim hlhs_lim
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hα_sum, one_smul,
        hαv_zero, add_zero]
    rcases exists_pos_of_sum_eq_one hα_sum with ⟨j₀, hj₀, hα₀_pos⟩
    have hpv_eq : p + v j₀ = p :=
      eq_of_mem_extremePoints_of_finset_sum hK_conv hp hα_nn hα_sum
        (fun j hj ↦ by simpa using hray j hj 1 zero_le_one) hp_comb hj₀ hα₀_pos
    have h1 := hv_norm j₀ hj₀
    rw [show v j₀ = 0 by simpa using hpv_eq, norm_zero] at h1
    exact zero_ne_one h1
  · rcases exists_subseq_bdd_of_not_tendsto_atTop hRinf with ⟨M, ψ₁, hψ₁, hM⟩
    rcases exists_subseq_finset_Icc U (fun k j ↦ r (ψ₁ k) j) (fun k j hj ↦
      ⟨hr_nn (ψ₁ k) j, (Finset.single_le_sum (fun i _ ↦ hr_nn (ψ₁ k) i) hj).trans (hM k)⟩)
      with ⟨rLim, ψ₂, hψ₂, hrLim_nn, hrLim_lim⟩
    let ψ : ℕ → ℕ := ψ₁ ∘ ψ₂
    have hψ : StrictMono ψ := hψ₁.comp hψ₂
    have hwU_zero : ∀ j ∈ U, Tendsto (fun k ↦ w (φ (ψ k)) j) atTop (𝓝 (0 : ℝ)) := fun j hj ↦ by
      have hdiv : (fun k ↦ w (φ (ψ k)) j) = fun k ↦ r (ψ k) j / ‖x (φ (ψ k)) j - p‖ := by
        ext k
        have hpos : 0 < ‖x (φ (ψ k)) j - p‖ := lt_of_lt_of_le hδ (hdist _ (hxX (φ (ψ k)) j))
        simp [r, mul_div_cancel_right₀ _ hpos.ne']
      rw [hdiv]
      exact (hrLim_lim j hj).div_atTop ((hU_inf j hj).comp hψ.tendsto_atTop)
    have hlam_sum : ∑ j ∈ B, lam j = 1 := by
      have hlim_all : Tendsto (fun k ↦ ∑ j ∈ B, w (φ (ψ k)) j + ∑ j ∈ U, w (φ (ψ k)) j) atTop
          (𝓝 (∑ j ∈ B, lam j + ∑ j ∈ U, (0 : ℝ))) :=
        (tendsto_sum_finset B fun j hj ↦ (hlam_lim j hj).comp hψ.tendsto_atTop).add
          (tendsto_sum_finset U hwU_zero)
      have hconst : (fun k ↦ ∑ j ∈ B, w (φ (ψ k)) j + ∑ j ∈ U, w (φ (ψ k)) j) =
          fun _ ↦ (1 : ℝ) := by
        ext k; rw [← Finset.sum_union hBU_disj, hBU_union, hw_sum]
      rw [hconst, Finset.sum_const_zero, add_zero] at hlim_all
      exact tendsto_nhds_unique hlim_all tendsto_const_nhds
    have hsub0 : Tendsto (fun k ↦ pSeq (φ (ψ k)) - p) atTop (𝓝 0) := by
      simpa using (hpSeq_lim.comp (hφ.comp hψ).tendsto_atTop).sub (tendsto_const_nhds (x := p))
    have hsub_lim : Tendsto (fun k ↦ pSeq (φ (ψ k)) - p) atTop
        (𝓝 (∑ j ∈ B, lam j • (a j - p) + ∑ j ∈ U, rLim j • v j)) := by
      have heq : (fun k ↦ pSeq (φ (ψ k)) - p) =
          fun k ↦ ∑ j ∈ B, w (φ (ψ k)) j • (x (φ (ψ k)) j - p) +
            ∑ j ∈ U, r (ψ k) j • (‖x (φ (ψ k)) j - p‖⁻¹ • (x (φ (ψ k)) j - p)) :=
        funext fun k ↦ hsub_rep (ψ k)
      rw [heq]
      refine (tendsto_sum_finset B fun j hj ↦
        ((hlam_lim j hj).comp hψ.tendsto_atTop).smul
          (((ha_lim j hj).comp hψ.tendsto_atTop).sub (tendsto_const_nhds (x := p)))).add ?_
      exact tendsto_sum_finset U fun j hj ↦
        (hrLim_lim j hj).smul ((hU_dir j hj).comp hψ.tendsto_atTop)
    let aBar : Fin n → ℝ := ∑ j ∈ B, lam j • a j
    let wVec : Fin n → ℝ := ∑ j ∈ U, rLim j • v j
    have haBar_eq : aBar - p + wVec = 0 := by
      simpa [aBar, wVec, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hlam_sum]
        using tendsto_nhds_unique hsub_lim hsub0
    have haBar_mem : aBar ∈ K :=
      hK_conv.sum_mem hlam_nn hlam_sum (fun j hj ↦ hXK (ha_mem j hj))
    have hpw_mem : p + wVec ∈ K := by
      set S : ℝ := ∑ j ∈ U, rLim j with hS_def
      rcases eq_or_lt_of_le (Finset.sum_nonneg hrLim_nn) with hS0 | hSpos
      · have hr0 : ∀ j ∈ U, rLim j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hrLim_nn).mp hS0.symm
        have hw0 : wVec = 0 := Finset.sum_eq_zero fun j hj ↦ by rw [hr0 j hj, zero_smul]
        simpa [hw0] using hpK
      · have hSpos' : 0 < S := hSpos
        have hpw_comb : ∑ j ∈ U, (rLim j / S) • (p + S • v j) = p + wVec := by
          simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_div,
            ← hS_def, div_self hSpos'.ne', one_smul]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, div_mul_cancel₀ _ hSpos'.ne']
        rw [← hpw_comb]
        refine hK_conv.sum_mem (fun j hj ↦ div_nonneg (hrLim_nn j hj) hSpos'.le)
          (by rw [← Finset.sum_div, ← hS_def, div_self hSpos'.ne'])
          (fun j hj ↦ hray j hj S hSpos'.le)
    have hmid : p ∈ openSegment ℝ aBar (p + wVec) := by
      refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
      have h1 : aBar + wVec = p := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_assoc,
        add_left_comm, add_comm] using haBar_eq)
      have hadd : aBar + (p + wVec) = (2 : ℝ) • p := by
        rw [two_smul]; calc aBar + (p + wVec) = (aBar + wVec) + p := by abel
          _ = p + p := by rw [h1]
      rw [← smul_add, hadd, smul_smul]; norm_num
    have haBar_eq_p : aBar = p := (mem_extremePoints_iff_left.mp hp).2 aBar haBar_mem
      (p + wVec) hpw_mem hmid
    rcases exists_pos_of_sum_eq_one hlam_sum with ⟨j₀, hj₀, hlam₀⟩
    have haj₀_eq : a j₀ = p :=
      eq_of_mem_extremePoints_of_finset_sum hK_conv hp hlam_nn hlam_sum
        (fun j hj ↦ hXK (ha_mem j hj)) haBar_eq_p hj₀ hlam₀
    have hge := hdist (a j₀) (ha_mem j₀ hj₀)
    rw [haj₀_eq, sub_self, norm_zero] at hge
    linarith

end Klee

section LocalPolyhedrality

/-- Any two points of `intPoints (Fin n)` at distance `< 1` are equal. -/
private lemma eq_of_mem_intPoints_of_dist_lt_one {n : ℕ} {a b : Fin n → ℝ}
    (ha : a ∈ intPoints (Fin n)) (hb : b ∈ intPoints (Fin n)) (hdist : dist a b < 1) :
    a = b := by
  ext i
  rcases mem_intPoints_iff.mp ha i with ⟨za, hza⟩
  rcases mem_intPoints_iff.mp hb i with ⟨zb, hzb⟩
  have h1 : dist (a i) (b i) < 1 := lt_of_le_of_lt (dist_le_pi_dist a b i) hdist
  rw [Real.dist_eq, ← hza, ← hzb, ← Int.cast_sub, ← Int.cast_abs] at h1
  have h2 : |za - zb| < 1 := by exact_mod_cast h1
  rw [← hza, ← hzb, sub_eq_zero.mp (Int.abs_lt_one_iff.mp h2)]

/-- Every subset of `intPoints (Fin n)` is closed in `Fin n → ℝ`. -/
private lemma isClosed_of_subset_intPoints {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : X ⊆ intPoints (Fin n)) : IsClosed X := by
  refine IsSeqClosed.isClosed fun u y hu hy ↦ ?_
  rcases Metric.cauchySeq_iff.mp hy.cauchySeq 1 zero_lt_one with ⟨N, hN⟩
  have hev : ∀ k ≥ N, u k = u N := fun k hk ↦
    eq_of_mem_intPoints_of_dist_lt_one (hX (hu k)) (hX (hu N)) (hN k hk N le_rfl)
  rw [tendsto_nhds_unique hy (tendsto_atTop_of_eventually_const hev)]
  exact hu N

/-- The intersection of `intPoints (Fin n)` with any axis-aligned box is finite. -/
private lemma finite_intPoints_inter_Icc {n : ℕ} (l u : Fin n → ℝ) :
    (intPoints (Fin n) ∩ Set.Icc l u).Finite := by
  let S : Set (Fin n → ℤ) := Set.pi Set.univ fun i ↦ Set.Icc ⌈l i⌉ ⌊u i⌋
  have hS : S.Finite := Set.Finite.pi fun i ↦ Set.finite_Icc ⌈l i⌉ ⌊u i⌋
  refine (hS.image (fun z : Fin n → ℤ ↦ fun i ↦ (z i : ℝ))).subset ?_
  intro x ⟨hx_int, hx_lo, hx_hi⟩
  choose z hz using mem_intPoints_iff.mp hx_int
  refine ⟨z, fun i _ ↦ ?_, funext hz⟩
  exact ⟨Int.ceil_le.mpr (by rw [hz i]; exact hx_lo i),
    Int.le_floor.mpr (by rw [hz i]; exact hx_hi i)⟩

/-- Any subset of `ℝ` has at most two extreme points, hence finitely many. -/
private lemma finite_extremePoints_real (S : Set ℝ) : (S.extremePoints ℝ).Finite := by
  have no_mid : ∀ {a b c : ℝ}, a ∈ S.extremePoints ℝ → b ∈ S.extremePoints ℝ →
      c ∈ S.extremePoints ℝ → a < b → b < c → False := fun {a b c} ha hb hc hab hbc ↦
    hab.ne ((mem_extremePoints_iff_left.mp hb).2 a (extremePoints_subset ha) c
      (extremePoints_subset hc) (by rw [openSegment_eq_Ioo (hab.trans hbc)]; exact ⟨hab, hbc⟩))
  rcases (S.extremePoints ℝ).eq_empty_or_nonempty with hemp | ⟨a, ha⟩
  · rw [hemp]; exact Set.finite_empty
  rcases (S.extremePoints ℝ \ {a}).eq_empty_or_nonempty with hemp | ⟨b, hb, hba⟩
  · exact (Set.finite_singleton a).subset fun x hx ↦ by
      by_contra hxa; have : x ∈ S.extremePoints ℝ \ {a} := ⟨hx, hxa⟩; rw [hemp] at this; exact this
  · refine (Set.Finite.insert a (Set.finite_singleton b)).subset fun x hx ↦ ?_
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    rcases h with ⟨hxa, hxb⟩
    rcases lt_or_gt_of_ne (Ne.symm hba) with hab | hba'
    · rcases lt_or_gt_of_ne hxa with hxa' | hax'
      · exact no_mid hx ha hb hxa' hab
      · rcases lt_or_gt_of_ne hxb with hxb' | hbx'
        · exact no_mid ha hx hb hax' hxb'
        · exact no_mid ha hb hx hab hbx'
    · rcases lt_or_gt_of_ne hxb with hxb' | hbx'
      · exact no_mid hx hb ha hxb' hba'
      · rcases lt_or_gt_of_ne hxa with hxa' | hax'
        · exact no_mid hb hx ha hbx' hxa'
        · exact no_mid hb ha hx hba' hax'

/-- If a convex set `S` admits an injective linear functional `f : (Fin n → ℝ) →ₗ[ℝ] ℝ` on `S`,
then `S` has finitely many extreme points. -/
private lemma finite_extremePoints_of_injOn_linearMap {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : Convex ℝ S) (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hinj : Set.InjOn f S) :
    (S.extremePoints ℝ).Finite := by
  have himg : f '' S.extremePoints ℝ ⊆ (f '' S).extremePoints ℝ := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_extremePoints_iff_left.mpr ⟨⟨x, extremePoints_subset hx, rfl⟩, ?_⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    have heq : a • x₁ + b • x₂ = x := hinj (hS hx₁ hx₂ ha.le hb.le hab) (extremePoints_subset hx)
      (by simpa [map_add, map_smul] using hcomb)
    rw [(mem_extremePoints_iff_left.mp hx).2 x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, heq⟩]
  exact Set.Finite.of_finite_image ((finite_extremePoints_real (f '' S)).subset himg)
    (hinj.mono extremePoints_subset)

/-- An extreme point of `K ∩ P` that lies in the interior of `P` is an extreme point of `K`,
provided `K` is convex. -/
private lemma mem_extremePoints_of_mem_inter_of_mem_nhds {n : ℕ} {K P : Set (Fin n → ℝ)}
    (hK : Convex ℝ K) {p : Fin n → ℝ} (hp : p ∈ (K ∩ P).extremePoints ℝ) (hP : P ∈ 𝓝 p) :
    p ∈ K.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨(extremePoints_subset hp).1, ?_⟩
  rintro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩
  have hcont : ∀ z : Fin n → ℝ, Tendsto (fun t : ℝ ↦ (1 - t) • p + t • z) (𝓝 0) (𝓝 p) := fun z ↦ by
    have hc : Continuous (fun t : ℝ ↦ (1 - t) • p + t • z) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    simpa using hc.tendsto 0
  rcases Metric.eventually_nhds_iff.mp (((hcont x₁).eventually hP).and ((hcont x₂).eventually hP))
    with ⟨ε, hε, hε_mem⟩
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht_le_one : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have ht_lt_eps : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  rcases hε_mem ht_lt_eps with ⟨hy₁P, hy₂P⟩
  let y₁ : Fin n → ℝ := (1 - t) • p + t • x₁
  let y₂ : Fin n → ℝ := (1 - t) • p + t • x₂
  have hpK : p ∈ K := (extremePoints_subset hp).1
  have hseg : p ∈ openSegment ℝ y₁ y₂ := by
    refine ⟨a, b, ha, hb, hab, ?_⟩
    ext i
    have hci : a * x₁ i + b * x₂ i = p i := by simpa using congrFun hcomb i
    dsimp [y₁, y₂]; linear_combination (1 - t) * p i * hab + t * hci
  have hy₁_eq : y₁ = p := (mem_extremePoints_iff_left.mp hp).2 y₁
    ⟨hK hpK hx₁ (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t), hy₁P⟩ y₂
    ⟨hK hpK hx₂ (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t), hy₂P⟩ hseg
  ext i
  have hi : (1 - t) * p i + t * x₁ i = p i := by simpa [y₁] using congrFun hy₁_eq i
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show t * (x₁ i - p i) = 0 by linarith)).resolve_left
    ht_pos.ne')

/-- A compact convex set in `Fin n → ℝ` with finitely many extreme points is a polytope. -/
private lemma isPolytope_of_isCompact_of_convex_of_finite_extremePoints {n : ℕ}
    {S : Set (Fin n → ℝ)} (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (hfin : (S.extremePoints ℝ).Finite) : Convex.IsPolytope S := by
  refine Convex.isPolytope_iff.mpr ⟨hfin.toFinset, ?_⟩
  have hkm : closure (convexHull ℝ (S.extremePoints ℝ)) = S :=
    closure_convexHull_extremePoints hcomp hconv
  have hclosed : IsClosed (convexHull ℝ (hfin.toFinset : Set (Fin n → ℝ))) :=
    (hfin.toFinset.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  calc convexHull ℝ (hfin.toFinset : Set (Fin n → ℝ))
      = closure (convexHull ℝ (hfin.toFinset : Set (Fin n → ℝ))) := hclosed.closure_eq.symm
    _ = closure (convexHull ℝ (S.extremePoints ℝ)) := by rw [hfin.coe_toFinset]
    _ = S := hkm

/-- Axis-aligned closed boxes in `Fin n → ℝ` are compact. -/
private lemma isCompact_Icc_pi {n : ℕ} (l u : Fin n → ℝ) : IsCompact (Set.Icc l u) := by
  have hEq : Set.Icc l u = Set.pi Set.univ fun i : Fin n ↦ Set.Icc (l i) (u i) := by
    ext x; simp [Pi.le_def]
  rw [hEq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Local polyhedrality of the closed convex hull of any planar integer set. -/
theorem isLocallyPolyhedral_closure_convexHull_of_dim_two
    {X : Set (Fin 2 → ℝ)} (hX : X ⊆ intPoints (Fin 2)) :
    IsLocallyPolyhedral (closure (convexHull ℝ X)) := by
  rw [isLocallyPolyhedral_iff]
  intro l u
  set K : Set (Fin 2 → ℝ) := closure (convexHull ℝ X)
  set P : Set (Fin 2 → ℝ) := Set.Icc l u
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ X).closure
  have hKP_comp : IsCompact (K ∩ P) := (isCompact_Icc_pi l u).inter_left isClosed_closure
  have hKP_conv : Convex ℝ (K ∩ P) := hK_conv.inter (convex_Icc l u)
  refine isPolytope_of_isCompact_of_convex_of_finite_extremePoints hKP_comp hKP_conv ?_
  have hfin_edge : ∀ (i : Fin 2) (c : ℝ),
      (((K ∩ P) ∩ {x : Fin 2 → ℝ | x i = c}).extremePoints ℝ).Finite := fun i c ↦ by
    have hconv_eq : Convex ℝ {x : Fin 2 → ℝ | x i = c} := fun x hx y hy a b _ _ hab ↦ by
      change a * x i + b * y i = c; rw [hx, hy, ← add_mul, hab, one_mul]
    refine finite_extremePoints_of_injOn_linearMap (hKP_conv.inter hconv_eq)
      (LinearMap.proj (1 - i)) fun x hx y hy h1 ↦ ?_
    ext j
    fin_cases i <;> fin_cases j
    · exact hx.2.trans hy.2.symm
    · exact h1
    · exact h1
    · exact hx.2.trans hy.2.symm
  have hfin_union :
      ((intPoints (Fin 2) ∩ P) ∪ ⋃ i : Fin 2,
        (((K ∩ P) ∩ {x | x i = l i}).extremePoints ℝ ∪
          ((K ∩ P) ∩ {x | x i = u i}).extremePoints ℝ)).Finite :=
    (finite_intPoints_inter_Icc l u).union
      (Set.finite_iUnion fun i ↦ (hfin_edge i (l i)).union (hfin_edge i (u i)))
  refine hfin_union.subset fun p hp ↦ ?_
  have hpP : p ∈ P := (extremePoints_subset hp).2
  by_cases hbd : ∃ i : Fin 2, p i = l i ∨ p i = u i
  · have hedge : ∀ (i : Fin 2) (c : ℝ), p i = c → p ∈ ((K ∩ P) ∩ {x | x i = c}).extremePoints ℝ :=
      fun i c hc ↦ inter_extremePoints_subset_extremePoints_of_subset
        Set.inter_subset_left ⟨⟨extremePoints_subset hp, hc⟩, hp⟩
    rcases hbd with ⟨i, hi | hi⟩
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inl (hedge i (l i) hi)⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inr (hedge i (u i) hi)⟩)
  push Not at hbd
  have hp_int : p ∈ Set.pi Set.univ fun i : Fin 2 ↦ Set.Ioo (l i) (u i) := fun i _ ↦
    ⟨lt_of_le_of_ne (hpP.1 i) (Ne.symm (hbd i).1), lt_of_le_of_ne (hpP.2 i) (hbd i).2⟩
  have hP_nhds : P ∈ 𝓝 p := Filter.mem_of_superset
    ((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds hp_int)
    (fun x hx ↦ ⟨fun i ↦ (hx i (Set.mem_univ i)).1.le, fun i ↦ (hx i (Set.mem_univ i)).2.le⟩)
  have hpK : p ∈ K.extremePoints ℝ := mem_extremePoints_of_mem_inter_of_mem_nhds hK_conv hp hP_nhds
  exact Or.inl ⟨hX (extremePoints_closure_convexHull_subset (isClosed_of_subset_intPoints hX) hpK),
    hpP⟩

/-- Local polyhedrality of the closed convex hull of any subset of $\mathbb{Z}^n$ in dimension
$n \le 2$. -/
theorem isLocallyPolyhedral_closure_convexHull_of_le_two
    {n : ℕ} (hn : n ≤ 2) {X : Set (Fin n → ℝ)} (hX : X ⊆ intPoints (Fin n)) :
    IsLocallyPolyhedral (closure (convexHull ℝ X)) := by
  match n, hn with
  | 0, _ =>
    refine isLocallyPolyhedral_iff.mpr fun l u ↦ ?_
    have hS_fin : (closure (convexHull ℝ X) ∩ Set.Icc l u).Finite := Set.toFinite _
    refine Convex.isPolytope_iff.mpr ⟨hS_fin.toFinset, ?_⟩
    rw [hS_fin.coe_toFinset, ((convex_convexHull ℝ X).closure.inter (convex_Icc l u)).convexHull_eq]
  | 1, _ =>
    refine isLocallyPolyhedral_iff.mpr fun l u ↦ ?_
    have hconv : Convex ℝ (closure (convexHull ℝ X) ∩ Set.Icc l u) :=
      (convex_convexHull ℝ X).closure.inter (convex_Icc l u)
    exact isPolytope_of_isCompact_of_convex_of_finite_extremePoints
      ((isCompact_Icc_pi l u).inter_left isClosed_closure) hconv
      (finite_extremePoints_of_injOn_linearMap hconv (LinearMap.proj (0 : Fin 1))
        fun x _ y _ h0 ↦ by ext i; fin_cases i; exact h0)
  | 2, _ => exact isLocallyPolyhedral_closure_convexHull_of_dim_two hX

end LocalPolyhedrality

section ParabolicExample

/-- The planar integer parabolic set $\{(x_1, x_2) \in \mathbb{Z}^2 \mid x_1^2 \le x_2\}$. -/
def parabolicIntSet : Set (Fin 2 → ℝ) :=
  {p : Fin 2 → ℝ | p ∈ intPoints (Fin 2) ∧ (p 0) ^ 2 ≤ p 1}

lemma parabolicIntSet_def :
    parabolicIntSet = {p : Fin 2 → ℝ | p ∈ intPoints (Fin 2) ∧ (p 0) ^ 2 ≤ p 1} := by rfl

@[simp]
lemma mem_parabolicIntSet_iff {p : Fin 2 → ℝ} :
    p ∈ parabolicIntSet ↔ p ∈ intPoints (Fin 2) ∧ (p 0) ^ 2 ≤ p 1 := by rfl

/-- The closed convex hull of the integer parabolic set is locally polyhedral. -/
theorem isLocallyPolyhedral_closure_convexHull_parabolicIntSet :
    IsLocallyPolyhedral (closure (convexHull ℝ parabolicIntSet)) :=
  isLocallyPolyhedral_closure_convexHull_of_dim_two fun _ hp ↦ hp.1

/-- The integer parabolic set cannot be written as $P \cap \mathbb{Z}^2$ for any polyhedron
$P = \{x \in \mathbb{R}^2 \mid M x \le d\}$. -/
theorem parabolicIntSet_ne_polyhedron_inter_intPoints
    (k : ℕ) (M : Matrix (Fin k) (Fin 2) ℝ) (d : Fin k → ℝ) :
    parabolicIntSet ≠ M.halfspacePolyhedron d ∩ intPoints (Fin 2) := by
  intro heq
  have hineq : ∀ (i : Fin k) (m : ℤ), M i 0 * (m : ℝ) + M i 1 * (m : ℝ) ^ 2 ≤ d i := by
    intro i m
    have hmem : ![(m : ℝ), ((m : ℝ) ^ 2)] ∈ parabolicIntSet := by
      refine ⟨mem_intPoints_iff.mpr fun j ↦ ?_, by simp⟩
      fin_cases j
      · exact ⟨m, rfl⟩
      · exact ⟨m ^ 2, by simp⟩
    rw [heq] at hmem
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      (Matrix.mem_halfspacePolyhedron_iff.mp hmem.1) i
  have hM1_le : ∀ i : Fin k, M i 1 ≤ 0 := fun i ↦ by
    by_contra hpos; push Not at hpos
    rcases exists_nat_gt ((|M i 0| + |d i| + 1) / M i 1 + 1) with ⟨N, hN⟩
    have hdiv_nn : (0 : ℝ) ≤ (|M i 0| + |d i| + 1) / M i 1 := div_nonneg (by positivity) hpos.le
    have hmul : |M i 0| + |d i| + 1 < M i 1 * (N : ℝ) := by
      have := (div_lt_iff₀ hpos).mp (show (|M i 0| + |d i| + 1) / M i 1 < (N : ℝ) by linarith)
      linarith
    have hle : M i 0 * (N : ℝ) + M i 1 * (N : ℝ) ^ 2 ≤ d i := by
      simpa using hineq i (N : ℤ)
    nlinarith [neg_abs_le (M i 0), le_abs_self (d i), abs_nonneg (d i)]
  have hM1_zero : ∀ i : Fin k, M i 1 = 0 → M i 0 = 0 ∧ 0 ≤ d i := fun i hi ↦ by
    have hlin : ∀ m : ℤ, M i 0 * (m : ℝ) ≤ d i := fun m ↦ by simpa [hi] using hineq i m
    have hM0 : M i 0 = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · rcases exists_nat_gt (|d i| / (-M i 0)) with ⟨N, hN⟩
        have h1 := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hN
        have h2 : -(M i 0 * (N : ℝ)) ≤ d i := by simpa using hlin (-(N : ℤ))
        linarith [le_abs_self (d i)]
      · rcases exists_nat_gt (|d i| / M i 0) with ⟨N, hN⟩
        have h1 := (div_lt_iff₀ hpos).mp hN
        have h2 : M i 0 * (N : ℝ) ≤ d i := by simpa using hlin (N : ℤ)
        linarith [le_abs_self (d i)]
    exact ⟨hM0, by simpa [hM0] using hlin 0⟩
  let f : Fin k → ℝ := fun i ↦ if M i 1 < 0 then (|M i 0| + |d i| + 1) / (-M i 1) else 0
  have hf_nn : ∀ i : Fin k, 0 ≤ f i := fun i ↦ by
    dsimp [f]; split_ifs with hi
    · exact div_nonneg (by positivity) (neg_pos.mpr hi).le
    · exact le_rfl
  rcases exists_nat_gt (2 + ∑ i : Fin k, f i) with ⟨N, hN⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hf_nn i]
  let pStar : Fin 2 → ℝ := ![(N : ℝ), (N : ℝ) ^ 2 - 1]
  have hpStar_int : pStar ∈ intPoints (Fin 2) := mem_intPoints_iff.mpr fun i ↦ by
    fin_cases i
    · exact ⟨(N : ℤ), by simp [pStar]⟩
    · exact ⟨(N : ℤ) ^ 2 - 1, by simp [pStar]⟩
  have hpStar_poly : pStar ∈ M.halfspacePolyhedron d := Matrix.mem_halfspacePolyhedron_iff.mpr
    fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pStar, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rcases eq_or_lt_of_le (hM1_le i) with hi0 | hineg
      · rcases hM1_zero i hi0 with ⟨h0, hd0⟩; simpa [hi0, h0] using hd0
      · have hle : f i ≤ ∑ j : Fin k, f j :=
          Finset.single_le_sum (fun j _ ↦ hf_nn j) (Finset.mem_univ i)
        have hfi : f i = (|M i 0| + |d i| + 1) / (-M i 1) := by simp [f, hineg]
        have hterm_le : (|M i 0| + |d i| + 1) / (-M i 1) ≤ (N : ℝ) - 1 := by linarith
        have hprod : |M i 0| + |d i| + 1 ≤ (-M i 1) * ((N : ℝ) - 1) := by
          have := (div_le_iff₀ (neg_pos.mpr hineg)).mp hterm_le; linarith
        nlinarith [le_abs_self (M i 0), neg_le_abs (d i), abs_nonneg (d i)]
  have hpStar_mem : pStar ∈ parabolicIntSet := by rw [heq]; exact ⟨hpStar_poly, hpStar_int⟩
  have hcontra : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 - 1 := by simpa [pStar] using hpStar_mem.2
  linarith

end ParabolicExample

end Papers.arxiv_2510_10966
