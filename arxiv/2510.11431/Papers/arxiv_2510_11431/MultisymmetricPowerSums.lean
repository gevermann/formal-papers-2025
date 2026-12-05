module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Fu, "A minimal and universal
   representation of fermionic wavefunctions (fermions = bosons + one)", arXiv:2510.11431 (v1),
   https://arxiv.org/abs/2510.11431. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11431.SymmetryAndLifting
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Data.Sym.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Set Embeddings and Multisymmetric Power Sums

This module formalizes Section 3 (Part A) of Liang Fu, *"A minimal and universal representation of
fermionic wavefunctions (fermions = bosons + one)"* (`arXiv:2510.11431v1`), proving under standard
Lean axioms:

* `Papers.arxiv_2510_11431.IsSetEmbeddingOn`: continuous $S_N$-invariant feature maps that
  separate particle permutation orbits on a domain $\Omega$.
* `Papers.arxiv_2510_11431.continuous_factor_through_setEmbedding`: on a compact domain $\Omega$,
  every continuous $S_N$-invariant function $\phi : \Omega \to \mathbb{C}$ factors as
  $\phi(\bm R) = f(\bm\xi(\bm R))$ for a globally continuous function $f : W \to \mathbb{C}$ on the
  feature space $W$ (Eq. `\eqref{phi-rho}`).
* `Papers.arxiv_2510_11431.MultiIndex`, `Papers.arxiv_2510_11431.multisymmetricPowerSum`,
  `Papers.arxiv_2510_11431.multisymmetricPowerSumMap`: the $\binom{N+d}{d} - 1$ multisymmetric
  power sums of total degree $1 \le k_1 + \dots + k_d \le N$ (Eq. `(14)`).
* `Papers.arxiv_2510_11431.card_multiIndex`: exact feature dimension count
  $\binom{N+d}{d} - 1$.
* `Papers.arxiv_2510_11431.multisymmetricPowerSumMap_separates_orbits` and
  `Papers.arxiv_2510_11431.isSetEmbedding_multisymmetricPowerSumMap`: Weyl–Dalbec–Vaccarino
  orbit separation establishing that the multisymmetric power sums form a set embedding.

## Source correspondence

* `main.tex` (`arXiv:2510.11431v1`), Section 3 Eqs. `\eqref{phi-rho}`
  and `(14)` (lines 275–290).
-/

public section

namespace Papers.arxiv_2510_11431

open Equiv Set Topology

section SetEmbeddings

/-- A continuous $S_N$-invariant feature map $\bm\xi : \Omega \to \beta$ is a *set embedding*
on $\Omega$ when $\bm\xi(\bm R) = \bm\xi(\bm R')$ if and only if $\bm R' = \sigma \cdot \bm R$
for some $\sigma \in S_N$ (`main.tex` Section 3, lines 277–282). -/
structure IsSetEmbeddingOn {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {N : ℕ}
    (Ω : Set (Fin N → α)) (ξ : (Fin N → α) → β) : Prop where
  /-- Continuity of $\bm\xi$ on $\Omega$. -/
  continuousOn : ContinuousOn ξ Ω
  /-- Permutation invariance of $\bm\xi$ on $\Omega$. -/
  symmetricOn : IsSymmetricOn Ω ξ
  /-- Orbit separation on $\Omega$: $\bm\xi(\bm R) = \bm\xi(\bm R') \iff \exists \sigma \in S_N,
  \bm R' = \sigma \cdot \bm R$. -/
  separates_orbits : ∀ {R R' : Fin N → α}, R ∈ Ω → R' ∈ Ω →
    (ξ R = ξ R' ↔ ∃ σ : Perm (Fin N), R' = permAction σ R)

/-- **Continuous Factorization through a Set Embedding** (`main.tex` Eq. `\eqref{phi-rho}`,
lines 277–282): on a compact domain $\Omega$, any continuous $S_N$-invariant function
$\phi : \Omega \to \mathbb{C}$ factors as $\phi(\bm R) = f(\bm\xi(\bm R))$ for a globally
continuous function $f : W \to \mathbb{C}$ on the feature space $W$. -/
theorem continuous_factor_through_setEmbedding {α W : Type*} [TopologicalSpace α]
    [NormedAddCommGroup W] {N : ℕ} {Ω : Set (Fin N → α)} (hΩ_comp : IsCompact Ω)
    {ξ : (Fin N → α) → W} (hξ : IsSetEmbeddingOn Ω ξ)
    {φ : (Fin N → α) → ℂ} (hφ_symm : IsSymmetricOn Ω φ) (hφ_cont : ContinuousOn φ Ω) :
    ∃ f : W → ℂ, Continuous f ∧ ∀ R ∈ Ω, φ R = f (ξ R) := by
  let K : Set W := ξ '' Ω
  have hK_comp : IsCompact K := hΩ_comp.image_of_continuousOn hξ.continuousOn
  have hK_closed : IsClosed K := hK_comp.isClosed
  let ξ_res : Ω → K := fun x ↦ ⟨ξ x.1, mem_image_of_mem ξ x.2⟩
  have hξ_res_cont : Continuous ξ_res :=
    (continuousOn_iff_continuous_domRestrict.mp hξ.continuousOn).codRestrict _
  have hξ_res_surj : Function.Surjective ξ_res := by
    rintro ⟨y, R, hR, rfl⟩
    exact ⟨⟨R, hR⟩, rfl⟩
  let f₀_fun : K → ℂ := fun y ↦ φ (Classical.choose y.2)
  have hf₀_eq : ∀ x : Ω, f₀_fun (ξ_res x) = φ x.1 := by
    intro x
    have hspec := Classical.choose_spec (ξ_res x).2
    obtain ⟨σ, hσ⟩ := (hξ.separates_orbits x.2 hspec.1).mp hspec.2.symm
    change φ (Classical.choose (ξ_res x).2) = φ x.1
    rw [hσ, hφ_symm σ x.2]
  have hf₀_cont : Continuous f₀_fun := by
    have : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_comp
    have hquot : Topology.IsQuotientMap ξ_res :=
      hξ_res_cont.isClosedMap.isQuotientMap hξ_res_cont hξ_res_surj
    rw [hquot.continuous_iff]
    have hcomp : f₀_fun ∘ ξ_res = fun x : Ω ↦ φ x.1 := funext hf₀_eq
    rw [hcomp]
    exact continuousOn_iff_continuous_domRestrict.mp hφ_cont
  let f₀ : C(K, ℂ) := ⟨f₀_fun, hf₀_cont⟩
  obtain ⟨g, hg⟩ := f₀.exists_restrict_eq hK_closed
  refine ⟨g, g.continuous, fun R hR ↦ ?_⟩
  have h1 : g (ξ_res ⟨R, hR⟩) = f₀ (ξ_res ⟨R, hR⟩) := DFunLike.congr_fun hg (ξ_res ⟨R, hR⟩)
  exact (hf₀_eq ⟨R, hR⟩).symm.trans h1.symm

end SetEmbeddings

section MultisymmetricDefinitions

/-- Multi-indices $\mathbf{k} = (k_1, \dots, k_d) \in \mathbb{N}^d$ with total degree
$1 \le k_1 + \dots + k_d \le N$ (`main.tex` Eq. `(14)`, line 285). -/
@[expose] def MultiIndex (d N : ℕ) : Type :=
  { k : Fin d → ℕ // 1 ≤ ∑ l : Fin d, k l ∧ ∑ l : Fin d, k l ≤ N }

/-- Finset of all valid multi-indices of total degree $1 \le k_1 + \dots + k_d \le N$. -/
def MultiIndex.finset (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)).filter
    fun k ↦ 1 ≤ ∑ l : Fin d, k l ∧ ∑ l : Fin d, k l ≤ N

lemma MultiIndex.mem_finset {d N : ℕ} {k : Fin d → ℕ} :
    k ∈ MultiIndex.finset d N ↔ 1 ≤ ∑ l : Fin d, k l ∧ ∑ l : Fin d, k l ≤ N := by
  simp only [MultiIndex.finset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  rintro ⟨_, hsum⟩ l
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans hsum

instance instFintypeMultiIndex (d N : ℕ) : Fintype (MultiIndex d N) :=
  Fintype.subtype (MultiIndex.finset d N) fun _ ↦ MultiIndex.mem_finset

@[ext]
lemma MultiIndex.ext {d N : ℕ} {k₁ k₂ : MultiIndex d N} (h : k₁.1 = k₂.1) : k₁ = k₂ :=
  Subtype.ext h

lemma MultiIndex.one_le_sum {d N : ℕ} (k : MultiIndex d N) : 1 ≤ ∑ l : Fin d, k.1 l :=
  k.2.1

lemma MultiIndex.sum_le {d N : ℕ} (k : MultiIndex d N) : ∑ l : Fin d, k.1 l ≤ N :=
  k.2.2

/-- Multisymmetric power sum $p_{\mathbf{k}}(\bm R) = \sum_{i=1}^N r_{i,1}^{k_1} \cdots
r_{i,d}^{k_d}$ (`main.tex` Eq. `(14)`, line 285). -/
def multisymmetricPowerSum {d : ℕ} (k : Fin d → ℕ) {N : ℕ}
    (R : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N, ∏ l : Fin d, (R i l) ^ (k l)

lemma multisymmetricPowerSum_def {d : ℕ} (k : Fin d → ℕ) {N : ℕ} :
    multisymmetricPowerSum k (N := N) = fun R ↦ ∑ i : Fin N, ∏ l : Fin d, (R i l) ^ (k l) := by
  unfold multisymmetricPowerSum
  rfl

@[simp]
lemma multisymmetricPowerSum_apply {d : ℕ} (k : Fin d → ℕ) {N : ℕ}
    (R : Fin N → EuclideanSpace ℝ (Fin d)) :
    multisymmetricPowerSum k R = ∑ i : Fin N, ∏ l : Fin d, (R i l) ^ (k l) := by
  unfold multisymmetricPowerSum
  rfl

/-- Vector of all multisymmetric power sums of total degree $1 \le |\mathbf{k}| \le N$
(`main.tex` Eq. `(14)`, lines 284–288). -/
def multisymmetricPowerSumMap (d N : ℕ) (R : Fin N → EuclideanSpace ℝ (Fin d)) :
    MultiIndex d N → ℝ :=
  fun k ↦ multisymmetricPowerSum k.1 R

lemma multisymmetricPowerSumMap_def (d N : ℕ) :
    multisymmetricPowerSumMap d N = fun R k ↦ multisymmetricPowerSum k.1 R := by
  unfold multisymmetricPowerSumMap
  rfl

@[simp]
lemma multisymmetricPowerSumMap_apply (d N : ℕ) (R : Fin N → EuclideanSpace ℝ (Fin d))
    (k : MultiIndex d N) :
    multisymmetricPowerSumMap d N R k = multisymmetricPowerSum k.1 R := by
  unfold multisymmetricPowerSumMap
  rfl

end MultisymmetricDefinitions

section FeatureCountAndSymmetry

private def weakCompFinset (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)).filter
    fun k ↦ ∑ l : Fin d, k l ≤ N

private lemma mem_weakCompFinset {d N : ℕ} {k : Fin d → ℕ} :
    k ∈ weakCompFinset d N ↔ ∑ l : Fin d, k l ≤ N := by
  simp only [weakCompFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro hsum l
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans hsum

private lemma card_weakCompFinset (d N : ℕ) :
    (weakCompFinset d N).card = Nat.choose (N + d) d := by
  have hbij : (weakCompFinset d N).card =
      (Finset.piAntidiag (Finset.univ : Finset (Fin (d + 1))) N).card := by
    refine Finset.card_bij
      (fun k _ ↦ Fin.snoc k (N - ∑ l : Fin d, k l)) ?_ ?_ ?_
    · intro k hk
      rw [mem_weakCompFinset] at hk
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      rw [Fin.sum_univ_castSucc]
      simp [Nat.add_sub_of_le hk]
    · intro k₁ _ k₂ _ heq
      have h1 := congr_arg Fin.init heq
      simpa only [Fin.init_snoc] using h1
    · intro s hs
      rw [Finset.mem_piAntidiag] at hs
      refine ⟨Fin.init s, mem_weakCompFinset.mpr ?_, ?_⟩
      · have hsum : (∑ l : Fin d, s l.castSucc) + s (Fin.last d) = N := by
          simpa only [Fin.sum_univ_castSucc] using hs.1
        exact Nat.le.intro hsum
      · have hsum : (∑ l : Fin d, s l.castSucc) + s (Fin.last d) = N := by
          simpa only [Fin.sum_univ_castSucc] using hs.1
        have hlast : N - ∑ l : Fin d, Fin.init s l = s (Fin.last d) := by
          change N - ∑ l : Fin d, s l.castSucc = s (Fin.last d)
          omega
        rw [hlast]
        exact Fin.snoc_init_self s
  rw [hbij, ← Finset.map_sym_eq_piAntidiag, Finset.card_map, Finset.sym_univ, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_fin]
  have hsub : d + 1 + N - 1 = N + d := by omega
  rw [hsub, Nat.choose_symm_add]

/-- **Feature Space Dimension** (`main.tex` line 288): the number of multisymmetric power sums
of total degree $1 \le k_1 + \dots + k_d \le N$ equals $\binom{N+d}{d} - 1$. -/
theorem card_multiIndex (d N : ℕ) :
    Fintype.card (MultiIndex d N) = Nat.choose (N + d) d - 1 := by
  have hcard_eq : Fintype.card (MultiIndex d N) = (MultiIndex.finset d N).card :=
    @Fintype.card_of_subtype (Fin d → ℕ) _ (MultiIndex.finset d N)
      (fun _ ↦ MultiIndex.mem_finset) (instFintypeMultiIndex d N)
  rw [hcard_eq]
  have hins : weakCompFinset d N = insert 0 (MultiIndex.finset d N) := by
    ext k
    simp only [mem_weakCompFinset, Finset.mem_insert, MultiIndex.mem_finset]
    constructor
    · intro hk
      by_cases h0 : k = 0
      · exact Or.inl h0
      · right
        refine ⟨?_, hk⟩
        have hne : ∑ l : Fin d, k l ≠ 0 := by
          intro hsum
          apply h0
          ext l
          exact Finset.sum_eq_zero_iff.mp hsum l (Finset.mem_univ l)
        omega
    · rintro (rfl | ⟨_, hk⟩)
      · simp
      · exact hk
  have hnotmem : (0 : Fin d → ℕ) ∉ MultiIndex.finset d N := by
    simp [MultiIndex.mem_finset]
  have hcard : (weakCompFinset d N).card = (MultiIndex.finset d N).card + 1 := by
    rw [hins, Finset.card_insert_of_notMem hnotmem]
  have hwc := card_weakCompFinset d N
  omega

/-- Each individual multisymmetric power sum is continuous on $(\mathbb{R}^d)^N$. -/
theorem multisymmetricPowerSum_continuous {d : ℕ} (k : Fin d → ℕ) {N : ℕ} :
    Continuous (multisymmetricPowerSum (N := N) k) := by
  unfold multisymmetricPowerSum
  classical
  have hterm : ∀ i : Fin N,
      Continuous (fun R : Fin N → EuclideanSpace ℝ (Fin d) ↦ ∏ l : Fin d, (R i l) ^ (k l)) := by
    intro i
    refine Finset.induction_on (Finset.univ : Finset (Fin d)) ?_ ?_
    · simpa using continuous_const
    · intro l s hls ih
      simp only [Finset.prod_insert hls]
      have hcoord : Continuous (fun R : Fin N → EuclideanSpace ℝ (Fin d) ↦ (R i l) ^ (k l)) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) l).comp (continuous_apply i)).pow (k l)
      exact hcoord.mul ih
  refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?_ ?_
  · simpa using continuous_const
  · intro i s his ih
    simp only [Finset.sum_insert his]
    exact (hterm i).add ih

/-- The multisymmetric power sum map $\bm\xi : (\mathbb{R}^d)^N \to \mathbb{R}^m$ is
continuous. -/
theorem multisymmetricPowerSumMap_continuous (d N : ℕ) :
    Continuous (multisymmetricPowerSumMap d N) :=
  continuous_pi fun k ↦ multisymmetricPowerSum_continuous k.1

/-- Each individual multisymmetric power sum is permutation-invariant. -/
theorem multisymmetricPowerSum_isSymmetric {d : ℕ} (k : Fin d → ℕ) {N : ℕ}
    (Ω : Set (Fin N → EuclideanSpace ℝ (Fin d))) :
    IsSymmetricOn Ω (multisymmetricPowerSum k) := by
  intro σ R _
  simp only [multisymmetricPowerSum_apply, permAction_apply]
  exact Equiv.sum_comp σ fun i ↦ ∏ l : Fin d, (R i l) ^ (k l)

/-- The multisymmetric power sum map is permutation-invariant. -/
theorem multisymmetricPowerSumMap_isSymmetric (d N : ℕ)
    (Ω : Set (Fin N → EuclideanSpace ℝ (Fin d))) :
    IsSymmetricOn Ω (multisymmetricPowerSumMap d N) := by
  intro σ R hR
  ext k
  exact multisymmetricPowerSum_isSymmetric k.1 Ω σ hR

end FeatureCountAndSymmetry

section OrbitSeparation

private lemma sum_linear_pow_eq_sum_powerSum {d N : ℕ}
    (R : Fin N → EuclideanSpace ℝ (Fin d)) (t : Fin d → ℝ) (m : ℕ) :
    (∑ i : Fin N, (∑ l : Fin d, t l * R i l) ^ m) =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) m,
        (Nat.multinomial Finset.univ k : ℝ) * (∏ l : Fin d, t l ^ (k l)) *
          multisymmetricPowerSum k R := by
  simp_rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun l : Fin d ↦ t l * R _ l) m]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [multisymmetricPowerSum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

private lemma esymm_eq_of_sum_pow_eq {N : ℕ} {s s' : Multiset ℝ}
    (hpow : ∀ m, 1 ≤ m → m ≤ N → (s.map (· ^ m)).sum = (s'.map (· ^ m)).sum) :
    ∀ k ≤ N, s.esymm k = s'.esymm k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hkN
    cases k with
    | zero => simp
    | succ j =>
      have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have hN1 := Multiset.mul_esymm_eq_sum s (j + 1)
      have hN2 := Multiset.mul_esymm_eq_sum s' (j + 1)
      have hsum_eq :
          (∑ a ∈ Finset.antidiagonal (j + 1) with a.1 < j + 1,
            (-1) ^ a.1 * s.esymm a.1 * (s.map (· ^ a.2)).sum) =
          (∑ a ∈ Finset.antidiagonal (j + 1) with a.1 < j + 1,
            (-1) ^ a.1 * s'.esymm a.1 * (s'.map (· ^ a.2)).sum) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
        have ha1 : a.1 ≤ N := le_trans (Nat.le_of_lt ha.2) hkN
        have ha2_ge : 1 ≤ a.2 := by omega
        have ha2_le : a.2 ≤ N := by omega
        rw [ih a.1 ha.2 ha1, hpow a.2 ha2_ge ha2_le]
      have hmul : ((j + 1 : ℕ) : ℝ) * s.esymm (j + 1) =
          ((j + 1 : ℕ) : ℝ) * s'.esymm (j + 1) := by
        rw [hN1, hN2, hsum_eq]
      exact mul_left_cancel₀ hj_ne hmul

private lemma multiset_eq_of_sum_pow_eq {N : ℕ} {s s' : Multiset ℝ}
    (hs : s.card = N) (hs' : s'.card = N)
    (hpow : ∀ m, 1 ≤ m → m ≤ N → (s.map (· ^ m)).sum = (s'.map (· ^ m)).sum) :
    s = s' := by
  have hes : ∀ k ≤ N, s.esymm k = s'.esymm k := esymm_eq_of_sum_pow_eq hpow
  have hpoly : (s.map fun t : ℝ ↦ Polynomial.X - Polynomial.C t).prod =
      (s'.map fun t : ℝ ↦ Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hs, hs']
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hes j hjN]
  have hroots := congr_arg Polynomial.roots hpoly
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hroots

private lemma exists_separating_linear_form {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ t : Fin d → ℝ, ∀ u ∈ S, ∀ v ∈ S,
      (∑ l : Fin d, t l * u l) = (∑ l : Fin d, t l * v l) → u = v := by
  let nonzeroDiffs : Finset ℝ :=
    (((S ×ˢ S) ×ˢ (Finset.univ : Finset (Fin d))).image
      fun p ↦ |p.1.1 p.2 - p.1.2 p.2|).filter fun x ↦ 0 < x
  let δ_min : ℝ := if h : nonzeroDiffs.Nonempty then nonzeroDiffs.min' h else 1
  have hδ_pos : 0 < δ_min := by
    dsimp only [δ_min]
    split_ifs with h
    · rw [Finset.lt_min'_iff]
      intro x hx
      exact (Finset.mem_filter.mp hx).2
    · exact zero_lt_one
  have hδ_le : ∀ u ∈ S, ∀ v ∈ S, ∀ l : Fin d, u l ≠ v l → δ_min ≤ |u l - v l| := by
    intro u hu v hv l hne
    have hpos : 0 < |u l - v l| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hmem : |u l - v l| ∈ nonzeroDiffs := by
      simp only [nonzeroDiffs, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, and_true]
      exact ⟨⟨((u, v), l), ⟨hu, hv⟩, rfl⟩, hpos⟩
    have hne_set : nonzeroDiffs.Nonempty := ⟨_, hmem⟩
    dsimp only [δ_min]
    split_ifs
    exact Finset.min'_le _ _ hmem
  let Δ_max : ℝ := ∑ u ∈ S, ∑ v ∈ S, ∑ l : Fin d, |u l - v l|
  have hΔ_nonneg : 0 ≤ Δ_max :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hΔ_ge : ∀ u ∈ S, ∀ v ∈ S, ∀ l : Fin d, |u l - v l| ≤ Δ_max := by
    intro u hu v hv l
    have h1 : |u l - v l| ≤ ∑ l' : Fin d, |u l' - v l'| :=
      Finset.single_le_sum (f := fun l' ↦ |u l' - v l'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
    have h2 : (∑ l' : Fin d, |u l' - v l'|) ≤ ∑ v' ∈ S, ∑ l' : Fin d, |u l' - v' l'| :=
      Finset.single_le_sum (f := fun v' ↦ ∑ l' : Fin d, |u l' - v' l'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hv
    have h3 : (∑ v' ∈ S, ∑ l' : Fin d, |u l' - v' l'|) ≤ Δ_max :=
      Finset.single_le_sum (f := fun u' ↦ ∑ v' ∈ S, ∑ l' : Fin d, |u' l' - v' l'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hu
    exact h1.trans (h2.trans h3)
  let M : ℝ := 1 + Δ_max / δ_min
  have hM_ge_one : 1 ≤ M := by
    dsimp only [M]
    linarith [div_nonneg hΔ_nonneg hδ_pos.le]
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hM_sub : (M - 1) * δ_min = Δ_max := by
    have hδ_ne : δ_min ≠ 0 := ne_of_gt hδ_pos
    dsimp only [M]
    field_simp [hδ_ne]
    ring
  refine ⟨fun l ↦ M ^ l.val, fun u hu v hv heq ↦ ?_⟩
  by_contra hne_uv
  have hex : ∃ l : Fin d, u l ≠ v l := by
    by_contra hall
    push Not at hall
    apply hne_uv
    ext l
    exact hall l
  let bad : Finset ℕ := (Finset.univ.filter fun l : Fin d ↦ u l ≠ v l).image Fin.val
  have hbad_ne : bad.Nonempty := by
    rcases hex with ⟨l, hl⟩
    exact ⟨l.val, Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩, rfl⟩⟩
  let m : ℕ := bad.max' hbad_ne
  have hm_mem : m ∈ bad := Finset.max'_mem bad hbad_ne
  rcases Finset.mem_image.mp hm_mem with ⟨l₀, hl₀_filt, hl₀_val⟩
  have hl₀_ne : u l₀ ≠ v l₀ := (Finset.mem_filter.mp hl₀_filt).2
  have hhigh : ∀ l : Fin d, l₀.val < l.val → u l = v l := by
    intro l hlt
    by_contra hne_l
    have hl_bad : l.val ∈ bad :=
      Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne_l⟩, rfl⟩
    have hle_m : l.val ≤ m := Finset.le_max' bad l.val hl_bad
    rw [← hl₀_val] at hle_m
    exact Nat.not_lt_of_ge hle_m hlt
  let diff : ℕ → ℝ := fun j ↦ if hj : j < d then u ⟨j, hj⟩ - v ⟨j, hj⟩ else 0
  have hsum_zero : ∑ j ∈ Finset.range d, M ^ j * diff j = 0 := by
    have hsub : (∑ l : Fin d, M ^ l.val * (u l - v l)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      exact heq
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ M ^ j * diff j)]
    refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_) hsub
    simp only [diff, l.2, ↓reduceDIte]
  have htrunc : ∑ j ∈ Finset.range (l₀.val + 1), M ^ j * diff j = 0 := by
    rw [← hsum_zero]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt l₀.2)) fun j hj_d hj_m ↦ ?_
    rw [Finset.mem_range] at hj_d hj_m
    have hgt : l₀.val < j := by omega
    simp only [diff, hj_d, ↓reduceDIte, hhigh ⟨j, hj_d⟩ hgt, sub_self, mul_zero]
  rw [Finset.sum_range_succ] at htrunc
  have hlead : M ^ l₀.val * diff l₀.val = -(∑ j ∈ Finset.range l₀.val, M ^ j * diff j) :=
    eq_neg_of_add_eq_zero_right htrunc
  have hdiff_l₀ : diff l₀.val = u l₀ - v l₀ := by
    simp only [diff, l₀.2, ↓reduceDIte]
  have hlow_bound : M ^ l₀.val * δ_min ≤ M ^ l₀.val * |diff l₀.val| := by
    rw [hdiff_l₀]
    exact mul_le_mul_of_nonneg_left (hδ_le u hu v hv l₀ hl₀_ne) (pow_nonneg hM_pos.le _)
  have hhigh_bound : M ^ l₀.val * |diff l₀.val| ≤ (M ^ l₀.val - 1) * δ_min := by
    have habs : M ^ l₀.val * |diff l₀.val| = |M ^ l₀.val * diff l₀.val| := by
      rw [abs_mul, abs_of_pos (pow_pos hM_pos _)]
    rw [habs, hlead, abs_neg]
    calc
      |∑ j ∈ Finset.range l₀.val, M ^ j * diff j|
        ≤ ∑ j ∈ Finset.range l₀.val, |M ^ j * diff j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range l₀.val, M ^ j * |diff j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_pos (pow_pos hM_pos _)]
      _ ≤ ∑ j ∈ Finset.range l₀.val, M ^ j * ((M - 1) * δ_min) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjd : j < d := lt_trans (Finset.mem_range.mp hj) l₀.2
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM_pos.le _)
          simp only [diff, hjd, ↓reduceDIte, hM_sub]
          exact hΔ_ge u hu v hv ⟨j, hjd⟩
      _ = (∑ j ∈ Finset.range l₀.val, (M ^ (j + 1) - M ^ j)) * δ_min := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = (M ^ l₀.val - 1) * δ_min := by
          rw [Finset.sum_range_sub (fun j ↦ M ^ j) l₀.val, pow_zero]
  have hlt_strict : (M ^ l₀.val - 1) * δ_min < M ^ l₀.val * δ_min := by
    nlinarith
  linarith

private lemma multiset_ofList_ofFn_eq_of_map_injOn {N : ℕ} {α β : Type*}
    {S : Finset α} {R R' : Fin N → α} (hR : ∀ i, R i ∈ S) (hR' : ∀ i, R' i ∈ S)
    {φ : α → β} (hinj : Set.InjOn φ (S : Set α))
    (hmap : (Multiset.ofList (List.ofFn R)).map φ = (Multiset.ofList (List.ofFn R')).map φ) :
    Multiset.ofList (List.ofFn R) = Multiset.ofList (List.ofFn R') := by
  classical
  ext x
  by_cases hx : x ∈ S
  · have hcount : ∀ f : Fin N → α, (∀ i, f i ∈ S) →
        (Multiset.ofList (List.ofFn f)).count x =
          ((Multiset.ofList (List.ofFn f)).map φ).count (φ x) := by
      intro f hf
      have hlist : ∀ l : List α, (∀ y ∈ l, y ∈ S) →
          (Multiset.ofList l).count x = ((Multiset.ofList l).map φ).count (φ x) := by
        intro l
        induction l with
        | nil =>
          intro _
          rfl
        | cons a l ih =>
          intro hmem
          change (a ::ₘ Multiset.ofList l).count x = (φ a ::ₘ (Multiset.ofList l).map φ).count (φ x)
          by_cases hax : a = x
          · subst hax
            rw [Multiset.count_cons_self, Multiset.count_cons_self,
              ih fun y hy ↦ hmem y (List.mem_cons_of_mem a hy)]
          · have hφ : φ a ≠ φ x := fun h ↦ hax (hinj (hmem a List.mem_cons_self) hx h)
            rw [Multiset.count_cons_of_ne (Ne.symm hax), Multiset.count_cons_of_ne (Ne.symm hφ),
              ih fun y hy ↦ hmem y (List.mem_cons_of_mem a hy)]
      exact hlist (List.ofFn f) fun y hy ↦ by
        rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩
        exact hf i
    rw [hcount R hR, hcount R' hR', hmap]
  · have hnot : ∀ f : Fin N → α, (∀ i, f i ∈ S) →
        (Multiset.ofList (List.ofFn f)).count x = 0 := by
      intro f hf
      rw [Multiset.count_eq_zero, Multiset.mem_coe, List.mem_ofFn]
      rintro ⟨i, rfl⟩
      exact hx (hf i)
    rw [hnot R hR, hnot R' hR']

/-- **Weyl–Dalbec–Vaccarino Orbit Separation Theorem** (`main.tex` line 288): two $N$-particle
configurations $\bm R, \bm R' \in (\mathbb{R}^d)^N$ have identical multisymmetric power sums
of total degree $1 \le |\mathbf{k}| \le N$ if and only if $\bm R' = \sigma \cdot \bm R$ for some
permutation $\sigma \in S_N$. -/
theorem multisymmetricPowerSumMap_separates_orbits (d N : ℕ)
    (R R' : Fin N → EuclideanSpace ℝ (Fin d)) :
    multisymmetricPowerSumMap d N R = multisymmetricPowerSumMap d N R' ↔
      ∃ σ : Perm (Fin N), R' = permAction σ R := by
  constructor
  · intro heq
    classical
    let S : Finset (EuclideanSpace ℝ (Fin d)) :=
      Finset.univ.image R ∪ Finset.univ.image R'
    have hR_mem : ∀ i : Fin N, R i ∈ S := fun i ↦
      Finset.mem_union_left _ (Finset.mem_image_of_mem R (Finset.mem_univ i))
    have hR'_mem : ∀ i : Fin N, R' i ∈ S := fun i ↦
      Finset.mem_union_right _ (Finset.mem_image_of_mem R' (Finset.mem_univ i))
    obtain ⟨t, ht⟩ := exists_separating_linear_form S
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ∑ l : Fin d, t l * u l
    let s : Multiset ℝ := (Multiset.ofList (List.ofFn R)).map φ
    let s' : Multiset ℝ := (Multiset.ofList (List.ofFn R')).map φ
    have hs_card : s.card = N := by simp [s]
    have hs'_card : s'.card = N := by simp [s']
    have hpow : ∀ m, 1 ≤ m → m ≤ N → (s.map (· ^ m)).sum = (s'.map (· ^ m)).sum := by
      intro m hm1 hmN
      have hsum_s : (s.map (· ^ m)).sum = ∑ i : Fin N, (φ (R i)) ^ m := by
        simp [s, Function.comp_def, Fin.sum_univ_def, List.ofFn_eq_map]
      have hsum_s' : (s'.map (· ^ m)).sum = ∑ i : Fin N, (φ (R' i)) ^ m := by
        simp [s', Function.comp_def, Fin.sum_univ_def, List.ofFn_eq_map]
      rw [hsum_s, hsum_s', sum_linear_pow_eq_sum_powerSum R t m,
        sum_linear_pow_eq_sum_powerSum R' t m]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_sum : ∑ l : Fin d, k l = m := (Finset.mem_piAntidiag.mp hk).1
      let idx : MultiIndex d N := ⟨k, hk_sum ▸ hm1, hk_sum ▸ hmN⟩
      have hidx : multisymmetricPowerSum k R = multisymmetricPowerSum k R' :=
        congr_fun heq idx
      rw [hidx]
    have hmap_eq : (Multiset.ofList (List.ofFn R)).map φ =
        (Multiset.ofList (List.ofFn R')).map φ :=
      multiset_eq_of_sum_pow_eq hs_card hs'_card hpow
    have hmultiset_eq : Multiset.ofList (List.ofFn R) = Multiset.ofList (List.ofFn R') :=
      multiset_ofList_ofFn_eq_of_map_injOn hR_mem hR'_mem
        (fun u hu v hv huv ↦ ht u hu v hv huv) hmap_eq
    have hsym_eq : Sym.ofFn R = Sym.ofFn R' :=
      Sym.coe_injective (by simpa [Sym.coe_ofFn] using hmultiset_eq)
    obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hsym_eq
    exact ⟨σ, hσ.symm⟩
  · rintro ⟨σ, rfl⟩
    exact (multisymmetricPowerSumMap_isSymmetric d N univ σ (mem_univ R)).symm

/-- On any domain $\Omega \subseteq (\mathbb{R}^d)^N$, the multisymmetric power sum map
$\bm\xi(\bm R)$ is a continuous set embedding (`main.tex` lines 283–288). -/
theorem isSetEmbedding_multisymmetricPowerSumMap (d N : ℕ)
    (Ω : Set (Fin N → EuclideanSpace ℝ (Fin d))) :
    IsSetEmbeddingOn Ω (multisymmetricPowerSumMap d N) where
  continuousOn := (multisymmetricPowerSumMap_continuous d N).continuousOn
  symmetricOn := multisymmetricPowerSumMap_isSymmetric d N Ω
  separates_orbits _ _ := multisymmetricPowerSumMap_separates_orbits d N _ _

end OrbitSeparation

end Papers.arxiv_2510_11431
