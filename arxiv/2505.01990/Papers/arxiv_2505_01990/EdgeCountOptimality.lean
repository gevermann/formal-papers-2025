module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2505_01990.Defs
public import Papers.arxiv_2505_01990.Prelims
public import Papers.arxiv_2505_01990.VertexResampling
public import Papers.arxiv_2505_01990.PPTSampling
public import Papers.arxiv_2505_01990.PPTReduction
public import Papers.arxiv_2505_01990.Applications

import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex-Symmetrization and Edge-Counting Optimality for Planted Clique

This module constructs the uniform strict PPT vertex-symmetrization wrapper
`symmetrizeDistinguisher` (`applications.tex:50`) and proves the matching lower bound
`(1 - o_n(1)) * k^2 / (√π * n)` for the uniform strict PPT edge-counting distinguisher
`edgeCountTest` (`intro.tex:96-98`).
-/

public section

namespace Papers.arxiv_2505_01990

open Finset Filter Cslib Cslib.Probability Turing.MultiTapeTM
open scoped Cslib.Probability.PMF

/-! ### Uniform Strict PPT Vertex-Symmetrization & Edge-Counting Optimality -/

section SymmetrizationAndEdgeCount

/-- Uniform strict PPT vertex-symmetrization of a distinguisher `A` (`applications.tex:50`):
draws a near-uniform permutation via `samplePermSwaps n (wFn n)` and runs `A` on the permuted
graph. -/
@[expose] noncomputable def symmetrizeDistinguisher (A : Cslib.Crypto.Distinguisher)
    (wFn : ℕ → ℕ) : Cslib.Crypto.Distinguisher :=
  fun n gBits ↦ do
    let rs ← samplePermSwaps n (wFn n)
    A n (applyPermSwapsBits n rs gBits)

/-- `symmetrizeDistinguisher A wFn` is uniformly strict PPT whenever `A` is PPT and `wFn` is
unary-polytime. -/
theorem isPPT_symmetrizeDistinguisher {A : Cslib.Crypto.Distinguisher} (hA : IsPPT encBool A)
    {wFn : ℕ → ℕ} (hwFn : ComputableInPolyTime wFn encUnary encUnary) :
    IsPPT encBool (symmetrizeDistinguisher A wFn) := by
  change IsPPTOn (encPair encUnary encBits) encBool
    (fun p : ℕ × List Bool ↦ symmetrizeDistinguisher A wFn p.1 p.2)
  unfold symmetrizeDistinguisher
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.1)
      (encPair encUnary encBits) encUnary := ComputableInPolyTime.fst encUnary encBits
  have h1 : IsPPTOn (encPair encUnary encBits) (encList encNat)
      (fun p : ℕ × List Bool ↦ samplePermSwaps p.1 (wFn p.1)) :=
    isPPTOn_samplePermSwaps.preprocess (hn.prod (hwFn.comp hn))
  refine h1.bind_with ?_
  let hE := encPair (encPair encUnary encBits) (encList encNat)
  have hn' : ComputableInPolyTime (fun q : (ℕ × List Bool) × List ℕ ↦ q.1.1) hE encUnary :=
    (hn.comp (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ ↦ rfl
  have hg' : ComputableInPolyTime (fun q : (ℕ × List Bool) × List ℕ ↦ q.1.2) hE encBits :=
    ((ComputableInPolyTime.snd encUnary encBits).comp
      (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ ↦ rfl
  have hrs' : ComputableInPolyTime (fun q : (ℕ × List Bool) × List ℕ ↦ q.2) hE (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hperm : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List ℕ ↦ applyPermSwapsBits q.1.1 q.2 q.1.2) hE encBits :=
    (applyPermSwapsBits_polyTime.comp (hn'.prod (hrs'.prod hg'))).of_enc_eq fun _ ↦ rfl
  exact IsPPTOn.preprocess hA (hn'.prod hperm)

/-- Quantitative properties of `symmetrizeDistinguisher`:
(1) on any two `S_n`-invariant distributions (such as `plantedClique` and `erdosRenyi`), its
advantage differs from `A`'s by at most `4 * n^2 / 2^(wFn n)`;
(2) its `testExpectation` is within `2 * n^2 / 2^(wFn n)` in `L∞` of the exact vertex-symmetric
bounded function `f_sym(G) = 𝔼_{π}[testExpectation (runDistinguisher A n) (π · G)]`. -/
theorem symmetrizeDistinguisher_props (A : Cslib.Crypto.Distinguisher) (wFn : ℕ → ℕ) (n : ℕ) :
    let f_sym : GraphBits n → ℝ := fun G ↦
      expectPMF (PMF.uniformOfFintype (Equiv.Perm (Fin n)))
        fun π ↦ testExpectation (runDistinguisher A n) (permuteGraph π G)
    IsVertexSymmetric f_sym ∧
    (∀ G, |f_sym G| ≤ 1) ∧
    (∀ G, |testExpectation (runDistinguisher (symmetrizeDistinguisher A wFn) n) G - f_sym G| ≤
      2 * ((n : ℝ) ^ 2 / ((2 ^ wFn n : ℕ) : ℝ))) ∧
    (∀ (P N : PMF (GraphBits n)),
      markovPushforward (permuteChain n) P = P →
      markovPushforward (permuteChain n) N = N →
      |algAdv P N (runDistinguisher (symmetrizeDistinguisher A wFn) n) -
        algAdv P N (runDistinguisher A n)| ≤
        4 * ((n : ℝ) ^ 2 / ((2 ^ wFn n : ℕ) : ℝ))) := by
  intro f_sym
  let πLaw : PMF (Equiv.Perm (Fin n)) :=
    (ProbComp.eval (samplePermSwaps n (wFn n))).map (permOfSwapList n)
  have hdist_π : dist πLaw (PMF.uniformOfFintype (Equiv.Perm (Fin n))) ≤
      ((n : ℝ) ^ 2) / ((2 ^ wFn n : ℕ) : ℝ) := dist_eval_samplePermSwaps_le n (wFn n)
  have hte_bound (G : GraphBits n) : |testExpectation (runDistinguisher A n) G| ≤ 1 :=
    (abs_expectPMF_le _ _).trans (expectPMF_le_of_le _ fun b ↦ by rw [abs_signOfBool])
  have hrun_eq (G : GraphBits n) :
      testExpectation (runDistinguisher (symmetrizeDistinguisher A wFn) n) G =
        expectPMF πLaw fun π ↦ testExpectation (runDistinguisher A n) (permuteGraph π G) := by
    have hlaw : runDistinguisher (symmetrizeDistinguisher A wFn) n G =
        πLaw.bind fun π ↦ runDistinguisher A n (permuteGraph π G) := by
      simp only [runDistinguisher_eq_eval, symmetrizeDistinguisher, ProbComp.eval_bind, πLaw,
        PMF.bind_map]
      congr 1; funext rs
      rw [applyPermSwapsBits_encodeGraphBits]
      rfl
    rw [testExpectation_eq_expectPMF, hlaw, expectPMF_bind]
    rfl
  have hsym : IsVertexSymmetric f_sym := fun σ G ↦ by
    dsimp only [f_sym]
    rw [expectPMF_eq_sum, expectPMF_eq_sum]
    refine sum_bij (fun π _ ↦ π * σ) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ mul_right_cancel h)
      (fun π _ ↦ ⟨π * σ⁻¹, mem_univ _, by simp⟩) fun π _ ↦ ?_
    simp only [PMF.uniformOfFintype_apply]
    congr 1
    have hcomp : permuteGraph π (permuteGraph σ G) = permuteGraph (π * σ) G := by
      funext e
      simp only [permuteGraph_eq_comp]
      congr 1
      have hpair (τ : Equiv.Perm (Fin n)) (e₀ : Edge n) :
          ({(permuteEdge τ e₀).1.1, (permuteEdge τ e₀).1.2} : Finset (Fin n)) =
            {τ e₀.1.1, τ e₀.1.2} := by
        rw [permuteEdge_eq_ite]
        split_ifs
        · rfl
        · exact Finset.pair_comm _ _
      have heq_pair :
          ({(permuteEdge σ⁻¹ (permuteEdge π⁻¹ e)).1.1,
            (permuteEdge σ⁻¹ (permuteEdge π⁻¹ e)).1.2} : Finset (Fin n)) =
          {(permuteEdge (π * σ)⁻¹ e).1.1, (permuteEdge (π * σ)⁻¹ e).1.2} := by
        rw [hpair, hpair, mul_inv_rev]
        have h2 := hpair π⁻¹ e
        have hmem : ∀ v, (v = (permuteEdge π⁻¹ e).1.1 ∨ v = (permuteEdge π⁻¹ e).1.2) ↔
            (v = π⁻¹ e.1.1 ∨ v = π⁻¹ e.1.2) := fun v ↦ by
          simpa only [mem_insert, mem_singleton] using Finset.ext_iff.mp h2 v
        ext u
        simp only [mem_insert, mem_singleton, Equiv.Perm.mul_apply]
        constructor
        · rintro (rfl | rfl)
          · rcases (hmem (permuteEdge π⁻¹ e).1.1).mp (Or.inl rfl) with he | he <;> simp [he]
          · rcases (hmem (permuteEdge π⁻¹ e).1.2).mp (Or.inr rfl) with he | he <;> simp [he]
        · rintro (rfl | rfl)
          · rcases (hmem (π⁻¹ e.1.1)).mpr (Or.inl rfl) with he | he <;> simp [← he]
          · rcases (hmem (π⁻¹ e.1.2)).mpr (Or.inr rfl) with he | he <;> simp [← he]
      apply Subtype.ext
      have ha : (permuteEdge σ⁻¹ (permuteEdge π⁻¹ e)).1.1 ∈
          ({(permuteEdge (π * σ)⁻¹ e).1.1, (permuteEdge (π * σ)⁻¹ e).1.2} : Finset (Fin n)) := by
        rw [← heq_pair]; simp
      have hb : (permuteEdge σ⁻¹ (permuteEdge π⁻¹ e)).1.2 ∈
          ({(permuteEdge (π * σ)⁻¹ e).1.1, (permuteEdge (π * σ)⁻¹ e).1.2} : Finset (Fin n)) := by
        rw [← heq_pair]; simp
      rcases mem_insert.mp ha with h11 | h12 <;> rcases mem_insert.mp hb with h21 | h22
      · exact False.elim ((permuteEdge σ⁻¹ (permuteEdge π⁻¹ e)).2.ne (h11.trans h21.symm))
      · exact Prod.ext h11 (mem_singleton.mp h22)
      · have h12' := mem_singleton.mp h12
        have hlt1 := (permuteEdge σ⁻¹ (permuteEdge π⁻¹ e)).2
        have hlt2 := (permuteEdge (π * σ)⁻¹ e).2
        rw [h12', h21] at hlt1
        exact False.elim (lt_asymm hlt1 hlt2)
      · exact False.elim ((permuteEdge σ⁻¹ (permuteEdge π⁻¹ e)).2.ne
          ((mem_singleton.mp h12).trans (mem_singleton.mp h22).symm))
    rw [hcomp]
  have hf_bound (G : GraphBits n) : |f_sym G| ≤ 1 :=
    (abs_expectPMF_le _ _).trans (expectPMF_le_of_le _ fun π ↦ hte_bound (permuteGraph π G))
  have hLinf (G : GraphBits n) :
      |testExpectation (runDistinguisher (symmetrizeDistinguisher A wFn) n) G - f_sym G| ≤
        2 * ((n : ℝ) ^ 2 / ((2 ^ wFn n : ℕ) : ℝ)) := by
    rw [hrun_eq G]
    have hdiff := abs_expectPMF_sub_le_dist πLaw (PMF.uniformOfFintype (Equiv.Perm (Fin n)))
      (fun π ↦ testExpectation (runDistinguisher A n) (permuteGraph π G))
      (fun π ↦ hte_bound (permuteGraph π G))
    linarith
  refine ⟨hsym, hf_bound, hLinf, fun P N hP hN ↦ ?_⟩
  have hE_sym (Q : PMF (GraphBits n)) (hQ : markovPushforward (permuteChain n) Q = Q) :
      expectPMF Q f_sym = expectPMF Q (testExpectation (runDistinguisher A n)) := by
    have h1 : expectPMF (markovPushforward (permuteChain n) Q)
          (testExpectation (runDistinguisher A n)) = expectPMF Q f_sym := by
      rw [markovPushforward_eq_bind, expectPMF_bind]
      refine sum_congr rfl fun G _ ↦ ?_
      congr 1
      change expectPMF ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun π ↦ permuteGraph π G)
        (testExpectation (runDistinguisher A n)) = f_sym G
      rw [expectPMF_map]
    rw [← h1, hQ]
  have hdiff (Q : PMF (GraphBits n)) (hQ : markovPushforward (permuteChain n) Q = Q) :
      |expectPMF Q (testExpectation (runDistinguisher (symmetrizeDistinguisher A wFn) n)) -
        expectPMF Q (testExpectation (runDistinguisher A n))| ≤
        2 * ((n : ℝ) ^ 2 / ((2 ^ wFn n : ℕ) : ℝ)) := by
    rw [← hE_sym Q hQ, ← expectPMF_sub]
    exact (abs_expectPMF_le Q _).trans (expectPMF_le_of_le Q hLinf)
  rw [algAdv_eq_abs, algAdv_eq_abs]
  let fA := testExpectation (runDistinguisher A n)
  let fS := testExpectation (runDistinguisher (symmetrizeDistinguisher A wFn) n)
  have htri : |(|expectPMF P fS - expectPMF N fS|) - (|expectPMF P fA - expectPMF N fA|)| ≤
      |expectPMF P fS - expectPMF P fA| + |expectPMF N fS - expectPMF N fA| := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    have hrew : (expectPMF P fS - expectPMF N fS) - (expectPMF P fA - expectPMF N fA) =
        (expectPMF P fS - expectPMF P fA) + -(expectPMF N fS - expectPMF N fA) := by ring
    rw [hrew]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  change |(|expectPMF P fS - expectPMF N fS|) - (|expectPMF P fA - expectPMF N fA|)| ≤ _
  linarith [hdiff P hP, hdiff N hN]

/-- Elementary ratio lower bound for central binomial coefficients:
for `j ≤ m`, `((2 * m).choose (m - j) : ℝ) ≥
  (1 - (j : ℝ) ^ 2 / (m : ℝ)) * ((2 * m).choose m : ℝ)`. -/
private theorem choose_central_sub_ge (m j : ℕ) (hm : 1 ≤ m) (hj : j ≤ m) :
    (1 - (j : ℝ) ^ 2 / (m : ℝ)) * ((2 * m).choose m : ℝ) ≤ ((2 * m).choose (m - j) : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjm : j ≤ m := by omega
    have hstep : ((m : ℝ) - (j : ℝ)) * ((2 * m).choose (m - j) : ℝ) =
        ((m : ℝ) + (j : ℝ) + 1) * ((2 * m).choose (m - (j + 1)) : ℝ) := by
      have hnat : (m - j) * (2 * m).choose (m - j) =
          (m + j + 1) * (2 * m).choose (m - (j + 1)) := by
        have h1 := Nat.choose_succ_right_eq (2 * m) (m - (j + 1))
        have heq1 : m - (j + 1) + 1 = m - j := by omega
        have heq2 : 2 * m - (m - (j + 1)) = m + j + 1 := by omega
        rw [heq1, heq2] at h1
        linarith
      have hcast : (((m - j) * (2 * m).choose (m - j) : ℕ) : ℝ) =
          (((m + j + 1) * (2 * m).choose (m - (j + 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub hjm] at hcast
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hih := ih hjm
    have h1 : (1 - ((j + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ)) * ((m : ℝ) + (j : ℝ) + 1) ≤
        (1 - (j : ℝ) ^ 2 / (m : ℝ)) * ((m : ℝ) - (j : ℝ)) := by
      have hmj : (1 : ℝ) ≤ (m : ℝ) - (j : ℝ) := by exact_mod_cast (show 1 ≤ m - j by omega)
      have hnum : ((m : ℝ) - ((j + 1 : ℕ) : ℝ) ^ 2) * ((m : ℝ) + (j : ℝ) + 1) ≤
          ((m : ℝ) - (j : ℝ) ^ 2) * ((m : ℝ) - (j : ℝ)) := by
        push_cast
        have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
        nlinarith [sq_nonneg (j : ℝ)]
      have hdiv := div_le_div_of_nonneg_right hnum hm_pos.le
      have hL : ((m : ℝ) - ((j + 1 : ℕ) : ℝ) ^ 2) * ((m : ℝ) + (j : ℝ) + 1) / (m : ℝ) =
          (1 - ((j + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ)) * ((m : ℝ) + (j : ℝ) + 1) := by
        field_simp [hm_pos.ne']
      have hR : ((m : ℝ) - (j : ℝ) ^ 2) * ((m : ℝ) - (j : ℝ)) / (m : ℝ) =
          (1 - (j : ℝ) ^ 2 / (m : ℝ)) * ((m : ℝ) - (j : ℝ)) := by
        field_simp [hm_pos.ne']
      linarith
    have hch_nn : 0 ≤ ((2 * m).choose m : ℝ) := Nat.cast_nonneg _
    have hmj_nn : 0 ≤ (m : ℝ) - (j : ℝ) := by exact_mod_cast (show 0 ≤ m - j by omega)
    have h2 : (1 - ((j + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ)) * ((2 * m).choose m : ℝ) *
          ((m : ℝ) + (j : ℝ) + 1) ≤
        ((m : ℝ) + (j : ℝ) + 1) * ((2 * m).choose (m - (j + 1)) : ℝ) := by
      calc (1 - ((j + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ)) * ((2 * m).choose m : ℝ) *
            ((m : ℝ) + (j : ℝ) + 1)
          = (1 - ((j + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ)) * ((m : ℝ) + (j : ℝ) + 1) *
              ((2 * m).choose m : ℝ) := by ring
        _ ≤ (1 - (j : ℝ) ^ 2 / (m : ℝ)) * ((m : ℝ) - (j : ℝ)) * ((2 * m).choose m : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hch_nn
        _ = ((m : ℝ) - (j : ℝ)) * ((1 - (j : ℝ) ^ 2 / (m : ℝ)) * ((2 * m).choose m : ℝ)) := by ring
        _ ≤ ((m : ℝ) - (j : ℝ)) * ((2 * m).choose (m - j) : ℝ) :=
            mul_le_mul_of_nonneg_left hih hmj_nn
        _ = ((m : ℝ) + (j : ℝ) + 1) * ((2 * m).choose (m - (j + 1)) : ℝ) := hstep
    have hpos : 0 < (m : ℝ) + (j : ℝ) + 1 := by positivity
    nlinarith

/-- Lower bound on the probability that `Bin(L, 1/2)` lands in an interval of length `w` centered
around `L / 2`: for `L ≥ 2` and `w ≤ L / 2`, every `t` with `|2 * t - L| ≤ 2 * w` satisfies
`(L.choose t : ℝ) / 2 ^ L ≥ (1 - ((w + 1 : ℝ) ^ 2) / ((L / 2 : ℕ) : ℝ)) *
 √(2 / (π * (L + 2)))`. -/
private theorem binom_half_prob_ge (L w t : ℕ) (hL : 4 ≤ L) (ht_lo : L / 2 ≤ t + w)
    (ht_hi : t ≤ L / 2 + w) (hw : w + 1 ≤ L / 2) :
    (1 - ((w + 1 : ℕ) : ℝ) ^ 2 / ((L / 2 : ℕ) : ℝ)) *
        Real.sqrt (2 / (Real.pi * ((L : ℝ) + 2))) ≤
      (L.choose t : ℝ) / (2 : ℝ) ^ L := by
  set m := L / 2
  have hm : 2 ≤ m := by omega
  have h2m_le : 2 * m ≤ L := Nat.mul_div_le L 2
  rcases Nat.even_or_odd L with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmk : m = k := by omega
    rw [hmk] at hw ht_lo ht_hi hm ⊢
    rw [← two_mul]
    set j := if t ≤ k then k - t else t - k
    have hj_le : j ≤ w := by dsimp only [j]; split_ifs <;> omega
    have hch_eq : (2 * k).choose t = (2 * k).choose (k - j) := by
      dsimp only [j]
      split_ifs with h
      · congr 1; omega
      · rw [← Nat.choose_symm (by omega : t ≤ 2 * k)]; congr 1; omega
    rw [hch_eq]
    have h1 := choose_central_sub_ge k j (by omega) (by omega)
    have h2 : 1 - ((w + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ≤ 1 - (j : ℝ) ^ 2 / (k : ℝ) := by
      refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)) 1
      exact pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast (show j ≤ w + 1 by omega)) 2
    have h3 : (1 - ((w + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) * ((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k) ≤
        ((2 * k).choose (k - j) : ℝ) / (2 : ℝ) ^ (2 * k) :=
      div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)).trans h1) (by positivity)
    have hwal := sqrt_two_div_pi_le_centralBinom_div_pow k
    have hsq_le : Real.sqrt (2 / (Real.pi * (((2 * k : ℕ) : ℝ) + 2))) ≤
        Real.sqrt (2 / (Real.pi * (2 * (k : ℝ) + 1))) := by
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
      push_cast; nlinarith [Real.pi_pos]
    by_cases hnonneg : 0 ≤ 1 - ((w + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)
    · calc (1 - ((w + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) *
            Real.sqrt (2 / (Real.pi * (((2 * k : ℕ) : ℝ) + 2)))
          ≤ (1 - ((w + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) * (((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left (hsq_le.trans hwal) hnonneg
        _ = (1 - ((w + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) * ((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k) := by
            ring
        _ ≤ ((2 * k).choose (k - j) : ℝ) / (2 : ℝ) ^ (2 * k) := h3
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnonneg) (Real.sqrt_nonneg _)).trans
        (by positivity)
  · have hmk : m = k := by omega
    rw [hmk] at hw ht_lo ht_hi hm ⊢
    -- Use Pascal: `C(2k+1, t) = C(2k, t) + C(2k, t-1)`, both at distance `≤ w + 1` from `k`.
    have ht1 : 1 ≤ t := by omega
    have ht_lt : t ≤ 2 * k := by omega
    have hpas : ((2 * k + 1).choose t : ℝ) =
        ((2 * k).choose t : ℝ) + ((2 * k).choose (t - 1) : ℝ) := by
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht1
      simp only [Nat.add_sub_cancel]
      exact_mod_cast (Nat.choose_succ_succ (2 * k) t').trans (add_comm _ _)
    have hbound_even (s : ℕ) (hlo : k ≤ s + (w + 1)) (hhi : s ≤ k + (w + 1)) :
        (1 - ((w + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) * Real.sqrt (2 / (Real.pi * (2 * (k : ℝ) + 1))) ≤
          ((2 * k).choose s : ℝ) / (2 : ℝ) ^ (2 * k) := by
      set j := if s ≤ k then k - s else s - k
      have hj_le : j ≤ w + 1 := by dsimp only [j]; split_ifs <;> omega
      have hch_eq : (2 * k).choose s = (2 * k).choose (k - j) := by
        dsimp only [j]; split_ifs with h
        · congr 1; omega
        · rw [← Nat.choose_symm (by omega : s ≤ 2 * k)]; congr 1; omega
      rw [hch_eq]
      have h1 := choose_central_sub_ge k j (by omega) (by omega)
      have h2 : 1 - ((w + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ≤ 1 - (j : ℝ) ^ 2 / (k : ℝ) := by
        refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)) 1
        exact pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast hj_le) 2
      by_cases hnonneg : 0 ≤ 1 - ((w + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)
      · calc (1 - ((w + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) *
              Real.sqrt (2 / (Real.pi * (2 * (k : ℝ) + 1)))
            ≤ (1 - ((w + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) *
                (((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k)) :=
              mul_le_mul_of_nonneg_left (sqrt_two_div_pi_le_centralBinom_div_pow k) hnonneg
          _ = (1 - ((w + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) * ((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k) :=
              by ring
          _ ≤ ((2 * k).choose (k - j) : ℝ) / (2 : ℝ) ^ (2 * k) :=
              div_le_div_of_nonneg_right
                ((mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)).trans h1) (by positivity)
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnonneg) (Real.sqrt_nonneg _)).trans
          (by positivity)
    have hb1 := hbound_even t (by omega) (by omega)
    have hb2 := hbound_even (t - 1) (by omega) (by omega)
    have hsq_le : Real.sqrt (2 / (Real.pi * (((2 * k + 1 : ℕ) : ℝ) + 2))) ≤
        Real.sqrt (2 / (Real.pi * (2 * (k : ℝ) + 1))) := by
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
      push_cast; nlinarith [Real.pi_pos]
    rw [hpas, pow_succ, add_div]
    by_cases hnonneg : 0 ≤ 1 - ((w + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)
    · have havg : (1 - ((w + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) *
            Real.sqrt (2 / (Real.pi * (2 * (k : ℝ) + 1))) ≤
          ((2 * k).choose t : ℝ) / ((2 : ℝ) ^ (2 * k) * 2) +
            ((2 * k).choose (t - 1) : ℝ) / ((2 : ℝ) ^ (2 * k) * 2) := by
        have hrew (a : ℝ) : a / ((2 : ℝ) ^ (2 * k) * 2) = (a / (2 : ℝ) ^ (2 * k)) / 2 := by ring
        rw [hrew, hrew]; linarith
      exact (mul_le_mul_of_nonneg_left hsq_le hnonneg).trans havg
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnonneg) (Real.sqrt_nonneg _)).trans
        (by positivity)

private theorem card_cliqueEdges_eq_choose_two (n : ℕ) (x : Fin n → Bool) :
    (univ.filter fun e : Edge n ↦ x e.1.1 = true ∧ x e.1.2 = true).card =
      ((univ.filter fun v : Fin n ↦ x v = true).card).choose 2 := by
  classical
  let Ein : Finset (Edge n) := univ.filter fun e : Edge n ↦ x e.1.1 = true ∧ x e.1.2 = true
  let V : Finset (Fin n) := univ.filter fun v ↦ x v = true
  have hinj : Set.InjOn (fun e : Edge n ↦ ({e.1.1, e.1.2} : Finset (Fin n))) Ein := by
    intro e₁ _ e₂ _ heq
    dsimp only at heq
    apply Subtype.ext
    have h1 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) := by rw [← heq]; simp
    have h2 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) := by rw [← heq]; simp
    rcases mem_insert.mp h1 with h11 | h12
    · rcases mem_insert.mp h2 with h21 | h22
      · exfalso; exact e₁.2.ne (h11.trans h21.symm)
      · exact Prod.ext h11 (mem_singleton.mp h22)
    · rcases mem_insert.mp h2 with h21 | h22
      · exfalso
        have h12' := mem_singleton.mp h12
        have hlt1 : e₁.1.1 < e₁.1.2 := e₁.2
        have hlt2 : e₂.1.1 < e₂.1.2 := e₂.2
        rw [h12', h21] at hlt1
        exact lt_asymm hlt1 hlt2
      · exfalso; exact e₁.2.ne ((mem_singleton.mp h12).trans (mem_singleton.mp h22).symm)
  have himg : Ein.image (fun e : Edge n ↦ ({e.1.1, e.1.2} : Finset (Fin n))) =
    V.powersetCard 2 := by
    ext s
    simp only [mem_image, mem_powersetCard, Ein, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, ⟨h1, h2⟩, rfl⟩
      refine ⟨fun v hv ↦ ?_, card_pair e.2.ne⟩
      rcases mem_insert.mp hv with rfl | hv'
      · exact mem_filter.mpr ⟨mem_univ _, h1⟩
      · rw [mem_singleton.mp hv']; exact mem_filter.mpr ⟨mem_univ _, h2⟩
    · rintro ⟨hsub, hcard2⟩
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hcard2
      have hu : x u = true := (mem_filter.mp (hsub (mem_insert_self u {v}))).2
      have hv : x v = true := (mem_filter.mp (hsub (mem_insert_of_mem (mem_singleton_self v)))).2
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact ⟨⟨(u, v), hlt⟩, ⟨hu, hv⟩, rfl⟩
      · exact ⟨⟨(v, u), hgt⟩, ⟨hv, hu⟩, by ext w; simp [or_comm]⟩
  change Ein.card = V.card.choose 2
  rw [← card_image_of_injOn hinj, himg, card_powersetCard]

private theorem edgeCount_fixed_x_split (n : ℕ) (x : Fin n → Bool) :
    let M := n.choose 2
    let Ein : Finset (Edge n) := univ.filter fun e : Edge n ↦ x e.1.1 = true ∧ x e.1.2 = true
    let Eout : Finset (Edge n) := Einᶜ
    let r := Ein.card
    let cIn : (Ein → Bool) → ℕ := fun g₁ ↦ (univ.filter fun e : Ein ↦ g₁ e = true).card
    let cOut : (Eout → Bool) → ℕ := fun g₂ ↦ (univ.filter fun e : Eout ↦ g₂ e = true).card
    expectPMF (erdosRenyi n) (fun G ↦
        (if M < 2 * (univ.filter fun e : Edge n ↦ plantClique x G e = true).card
          then (1 : ℝ) else 0) -
        (if M < 2 * (univ.filter fun e : Edge n ↦ G e = true).card then (1 : ℝ) else 0)) =
      expectPMF (PMF.uniformOfFintype (Ein → Bool)) fun g₁ ↦
        expectPMF (PMF.uniformOfFintype (Eout → Bool)) fun g₂ ↦
          if M / 2 < r + cOut g₂ ∧ cIn g₁ + cOut g₂ ≤ M / 2 then (1 : ℝ) else 0 := by
  classical
  intro M Ein Eout r cIn cOut
  let splitE : GraphBits n ≃ (Ein → Bool) × (Eout → Bool) :=
    { toFun := fun G ↦ (fun e ↦ G e.1, fun e ↦ G e.1)
      invFun := fun p e ↦ if he : e ∈ Ein then p.1 ⟨e, he⟩ else p.2 ⟨e, mem_compl.mpr he⟩
      left_inv := fun G ↦ by funext e; by_cases he : e ∈ Ein <;> simp [he]
      right_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext
        (funext fun ⟨e, he⟩ ↦ by simp [he])
        (funext fun ⟨e, he⟩ ↦ by simp [mem_compl.mp he]) }
  have hcnt_G (G : GraphBits n) :
      (univ.filter fun e : Edge n ↦ G e = true).card =
        cIn (splitE G).1 + cOut (splitE G).2 := by
    have hdisj : Disjoint (Ein.filter fun e ↦ G e = true) (Eout.filter fun e ↦ G e = true) :=
      disjoint_compl_right.mono (filter_subset _ _) (filter_subset _ _)
    have hunion : (univ.filter fun e : Edge n ↦ G e = true) =
        (Ein.filter fun e ↦ G e = true) ∪ (Eout.filter fun e ↦ G e = true) := by
      ext e; simp [Eout]; tauto
    rw [hunion, card_union_of_disjoint hdisj]
    congr 1
    · refine card_bij (fun e he ↦ ⟨e, (mem_filter.mp he).1⟩) ?_ ?_ ?_
      · intro e he; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro b hb; exact ⟨b.1, mem_filter.mpr ⟨b.2, (mem_filter.mp hb).2⟩, rfl⟩
    · refine card_bij (fun e he ↦ ⟨e, (mem_filter.mp he).1⟩) ?_ ?_ ?_
      · intro e he; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro b hb; exact ⟨b.1, mem_filter.mpr ⟨b.2, (mem_filter.mp hb).2⟩, rfl⟩
  have hcnt_pl (G : GraphBits n) :
      (univ.filter fun e : Edge n ↦ plantClique x G e = true).card =
        r + cOut (splitE G).2 := by
    have hdisj : Disjoint Ein (Eout.filter fun e ↦ G e = true) :=
      disjoint_compl_right.mono subset_rfl (filter_subset _ _)
    have hunion : (univ.filter fun e : Edge n ↦ plantClique x G e = true) =
        Ein ∪ (Eout.filter fun e ↦ G e = true) := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_union, Ein, Eout, mem_compl, plantClique_eq_or,
        Bool.or_eq_true, Bool.and_eq_true]
      tauto
    rw [hunion, card_union_of_disjoint hdisj]
    congr 1
    refine card_bij (fun e he ↦ ⟨e, (mem_filter.mp he).1⟩) ?_ ?_ ?_
    · intro e he; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro b hb; exact ⟨b.1, mem_filter.mpr ⟨b.2, (mem_filter.mp hb).2⟩, rfl⟩
  have hcard_prod : Fintype.card (GraphBits n) =
      Fintype.card (Ein → Bool) * Fintype.card (Eout → Bool) := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr splitE
  simp only [expectPMF_eq_sum, erdosRenyi_eq_uniform, PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv,
    ENNReal.toReal_natCast, hcard_prod]
  rw [Nat.cast_mul, mul_inv]
  simp_rw [← mul_sum]
  rw [← mul_assoc, ← Fintype.sum_prod_type']
  congr 1
  refine sum_bij (fun G _ ↦ splitE G) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ splitE.injective h)
    (fun p _ ↦ ⟨splitE.symm p, mem_univ _, splitE.apply_symm_apply p⟩) fun G _ ↦ ?_
  rw [hcnt_pl G, hcnt_G G]
  have hle : cIn (splitE G).1 ≤ r := (card_filter_le _ _).trans (by simp [r])
  have hiff1 : M < 2 * (r + cOut (splitE G).2) ↔ M / 2 < r + cOut (splitE G).2 := by omega
  have hiff2 : M < 2 * (cIn (splitE G).1 + cOut (splitE G).2) ↔
      M / 2 < cIn (splitE G).1 + cOut (splitE G).2 := by omega
  simp only [hiff1, hiff2]
  by_cases h1 : M / 2 < r + cOut (splitE G).2
  · by_cases h2 : M / 2 < cIn (splitE G).1 + cOut (splitE G).2
    · have hnot : ¬cIn (splitE G).1 + cOut (splitE G).2 ≤ M / 2 := by omega
      simp [h1, h2, hnot]
    · have hle2 : cIn (splitE G).1 + cOut (splitE G).2 ≤ M / 2 := by omega
      simp [h1, h2, hle2]
  · have h2 : ¬M / 2 < cIn (splitE G).1 + cOut (splitE G).2 := by omega
    simp [h1, h2]

private theorem edgeCount_out_avg_ge {n : ℕ} (Ein : Finset (Edge n))
    (hL4 : 4 ≤ Einᶜ.card) (hr_le_L2 : Ein.card + 1 ≤ Einᶜ.card / 2)
    (hrM : 4 * Ein.card ≤ n.choose 2) :
    let M := n.choose 2
    let Eout := Einᶜ
    let r := Ein.card
    let L := Eout.card
    let cIn : (Ein → Bool) → ℕ := fun g₁ ↦ (univ.filter fun e : Ein ↦ g₁ e = true).card
    let cOut : (Eout → Bool) → ℕ := fun g₂ ↦ (univ.filter fun e : Eout ↦ g₂ e = true).card
    (r : ℝ) / 2 *
        ((1 - ((r + 1 : ℕ) : ℝ) ^ 2 / ((L / 2 : ℕ) : ℝ)) *
          Real.sqrt (2 / (Real.pi * ((L : ℝ) + 2)))) ≤
      expectPMF (PMF.uniformOfFintype (Ein → Bool)) fun g₁ ↦
        expectPMF (PMF.uniformOfFintype (Eout → Bool)) fun g₂ ↦
          if M / 2 < r + cOut g₂ ∧ cIn g₁ + cOut g₂ ≤ M / 2 then (1 : ℝ) else 0 := by
  classical
  intro M Eout r L cIn cOut
  have hrL : r + L = M := by
    have := card_add_card_compl Ein
    simp only [r, L, Eout, M, ← card_edge]
    exact this
  have hinner (g₁ : Ein → Bool) :
      ((r - cIn g₁ : ℕ) : ℝ) *
        ((1 - ((r + 1 : ℕ) : ℝ) ^ 2 / ((L / 2 : ℕ) : ℝ)) *
          Real.sqrt (2 / (Real.pi * ((L : ℝ) + 2)))) ≤
      expectPMF (PMF.uniformOfFintype (Eout → Bool)) fun g₂ ↦
        if M / 2 < r + cOut g₂ ∧ cIn g₁ + cOut g₂ ≤ M / 2 then (1 : ℝ) else 0 := by
    have hcin_le : cIn g₁ ≤ r := (card_filter_le _ _).trans (by simp [r])
    have hfib := sum_fiberwise_of_maps_to
      (s := (univ : Finset (Eout → Bool))) (t := range (L + 1))
      (g := cOut)
      (f := fun g₂ ↦ if M / 2 < r + cOut g₂ ∧ cIn g₁ + cOut g₂ ≤ M / 2 then (1 : ℝ) else 0)
      (fun g₂ _ ↦ mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp [L]))))
    have hcard_L (t : ℕ) : ((univ : Finset (Eout → Bool)).filter fun g₂ ↦ cOut g₂ = t).card =
        L.choose t := by
      let eL : Eout ≃ Fin L := (Fintype.equivFin Eout).trans (finCongr (Fintype.card_coe Eout))
      let phi : (Eout → Bool) ≃ (Fin L → Bool) := Equiv.arrowCongr eL (Equiv.refl Bool)
      rw [← card_hammingWeight L t]
      refine card_bij (fun g₂ _ ↦ phi g₂) ?_ ?_ ?_
      · intro g₂ hg₂
        rw [mem_filter] at hg₂ ⊢
        refine ⟨mem_univ _, ?_⟩
        rw [← hg₂.2]
        exact card_bij (fun i _ ↦ eL.symm i) (fun i hi ↦ by
          simp only [mem_filter, mem_univ, true_and, phi, Equiv.arrowCongr_apply] at hi ⊢; exact hi)
          (fun _ _ _ _ h ↦ eL.symm.injective h)
          (fun e he ↦ ⟨eL e, by
            simp only [mem_filter, mem_univ, true_and, phi, Equiv.arrowCongr_apply] at he ⊢
            simpa using he, by simp⟩)
      · intro _ _ _ _ h; exact phi.injective h
      · intro y hy
        rw [mem_filter] at hy
        refine ⟨phi.symm y, mem_filter.mpr ⟨mem_univ _, ?_⟩, phi.apply_symm_apply y⟩
        rw [← hy.2]
        exact card_bij (fun e _ ↦ eL e) (fun e he ↦ by
          simp only [mem_filter, mem_univ, true_and, phi, Equiv.arrowCongr_symm,
            Equiv.arrowCongr_apply] at he ⊢; exact he)
          (fun _ _ _ _ h ↦ eL.injective h)
          (fun i hi ↦ ⟨eL.symm i, by
            simp only [mem_filter, mem_univ, true_and, phi, Equiv.arrowCongr_symm,
              Equiv.arrowCongr_apply] at hi ⊢; simpa using hi, by simp⟩)
    have hexp_eq :
        expectPMF (PMF.uniformOfFintype (Eout → Bool)) (fun g₂ ↦
            if M / 2 < r + cOut g₂ ∧ cIn g₁ + cOut g₂ ≤ M / 2 then (1 : ℝ) else 0) =
        ∑ t ∈ Ioc (M / 2 - r) (M / 2 - cIn g₁), (L.choose t : ℝ) / (2 : ℝ) ^ L := by
      rw [expectPMF_eq_sum]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_sum, ← hfib]
      have hterm (t : ℕ) :
          ∑ g₂ ∈ univ with cOut g₂ = t,
            (if M / 2 < r + cOut g₂ ∧ cIn g₁ + cOut g₂ ≤ M / 2 then (1 : ℝ) else 0) =
          if M / 2 < r + t ∧ cIn g₁ + t ≤ M / 2 then (L.choose t : ℝ) else 0 := by
        rw [sum_congr rfl fun g₂ hg₂ ↦ by rw [(mem_filter.mp hg₂).2], sum_const,
          hcard_L t, nsmul_eq_mul]
        split_ifs <;> simp
      simp_rw [hterm, mul_sum]
      have hsub : Ioc (M / 2 - r) (M / 2 - cIn g₁) ⊆ range (L + 1) := by
        intro t ht; rw [mem_Ioc] at ht; rw [mem_range]; omega
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun t ht ↦ ?_
        rw [mem_Ioc] at ht
        have hcond : M / 2 < r + t ∧ cIn g₁ + t ≤ M / 2 := by omega
        simp only [hcond, and_self, ↓reduceIte, inv_mul_eq_div]
        push_cast; rfl
      · intro t _ ht
        rw [mem_Ioc] at ht
        have hnot : ¬(M / 2 < r + t ∧ cIn g₁ + t ≤ M / 2) := by omega
        simp [hnot]
    rw [hexp_eq]
    have hcard_Ioc : (Ioc (M / 2 - r) (M / 2 - cIn g₁)).card = r - cIn g₁ := by
      rw [Nat.card_Ioc]; omega
    calc ((r - cIn g₁ : ℕ) : ℝ) *
            ((1 - ((r + 1 : ℕ) : ℝ) ^ 2 / ((L / 2 : ℕ) : ℝ)) *
              Real.sqrt (2 / (Real.pi * ((L : ℝ) + 2))))
        = ∑ _t ∈ Ioc (M / 2 - r) (M / 2 - cIn g₁),
            (1 - ((r + 1 : ℕ) : ℝ) ^ 2 / ((L / 2 : ℕ) : ℝ)) *
              Real.sqrt (2 / (Real.pi * ((L : ℝ) + 2))) := by
            rw [sum_const, hcard_Ioc, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Ioc (M / 2 - r) (M / 2 - cIn g₁), (L.choose t : ℝ) / (2 : ℝ) ^ L := by
            refine sum_le_sum fun t ht ↦ ?_
            rw [mem_Ioc] at ht
            exact binom_half_prob_ge L r t hL4 (by omega) (by omega) hr_le_L2
  have hmean_diff : expectPMF (PMF.uniformOfFintype (Ein → Bool))
        (fun g₁ ↦ ((r - cIn g₁ : ℕ) : ℝ)) = (r : ℝ) / 2 := by
    have hinv_sym : expectPMF (PMF.uniformOfFintype (Ein → Bool))
          (fun g₁ ↦ ((r - cIn g₁ : ℕ) : ℝ)) =
        expectPMF (PMF.uniformOfFintype (Ein → Bool)) (fun g₁ ↦ (cIn g₁ : ℝ)) := by
      rw [expectPMF_eq_sum, expectPMF_eq_sum]
      refine sum_bij (fun g₁ _ e ↦ !g₁ e) (fun _ _ ↦ mem_univ _)
        (fun a b _ _ h ↦ by funext e; have := congrFun h e; simpa using this)
        (fun b _ ↦ ⟨fun e ↦ !b e, mem_univ _, by funext e; simp⟩) fun g₁ _ ↦ ?_
      simp only [PMF.uniformOfFintype_apply]
      congr 2
      have hcomp : cIn (fun e ↦ !g₁ e) + cIn g₁ = r := by
        dsimp only [cIn]
        have hdisj : Disjoint (univ.filter fun e : Ein ↦ (!g₁ e) = true)
            (univ.filter fun e : Ein ↦ g₁ e = true) := by
          rw [disjoint_left]; intro e h1 h2
          simp only [mem_filter, mem_univ, true_and] at h1 h2; rw [h2] at h1; simp at h1
        have hun : (univ.filter fun e : Ein ↦ (!g₁ e) = true) ∪
            (univ.filter fun e : Ein ↦ g₁ e = true) = univ := by
          ext e; simp only [mem_union, mem_filter, mem_univ, true_and]; cases g₁ e <;> simp
        rw [← card_union_of_disjoint hdisj, hun, card_univ, Fintype.card_coe]
      omega
    have hsum_r : expectPMF (PMF.uniformOfFintype (Ein → Bool))
          (fun g₁ ↦ ((r - cIn g₁ : ℕ) : ℝ)) +
        expectPMF (PMF.uniformOfFintype (Ein → Bool)) (fun g₁ ↦ (cIn g₁ : ℝ)) = (r : ℝ) := by
      rw [← expectPMF_add]
      have hpt (g₁ : Ein → Bool) : ((r - cIn g₁ : ℕ) : ℝ) + (cIn g₁ : ℝ) = (r : ℝ) := by
        have hle : cIn g₁ ≤ r := (card_filter_le _ _).trans (by simp [r])
        rw [Nat.cast_sub hle]; ring
      simp_rw [hpt, expectPMF_const]
    linarith only [hinv_sym, hsum_r]
  have havg := expectPMF_mono (PMF.uniformOfFintype (Ein → Bool)) hinner
  rwa [expectPMF_mul_const, hmean_diff] at havg

private theorem edgeCount_fixed_x_gap_ge {n : ℕ} (hn : 16 ≤ n) {α ε : ℝ}
    (h256a : 256 * (n : ℝ) ^ (-(4 * α)) ≤ ε / 4)
    (h16b : 16 * (n : ℝ) ^ (-(2 * α)) ≤ 1 / 2)
    (hk8 : (8 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - α))
    (x : Fin n → Bool)
    (hs : (univ.filter fun v : Fin n ↦ x v = true).card ≤
      Nat.floor (2 * (n : ℝ) ^ ((1 : ℝ) / 2 - α))) :
    (1 - ε / 4) * (((univ.filter fun v : Fin n ↦ x v = true).card).choose 2 : ℝ) /
        (Real.sqrt Real.pi * (n : ℝ)) ≤
      expectPMF (erdosRenyi n) fun G ↦
        (if n.choose 2 < 2 * (univ.filter fun e : Edge n ↦ plantClique x G e = true).card
          then (1 : ℝ) else 0) -
        (if n.choose 2 < 2 * (univ.filter fun e : Edge n ↦ G e =
          true).card then (1 : ℝ) else 0) := by
  classical
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set k : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2 - α)
  have hk0 : 0 < k := Real.rpow_pos_of_pos hnR _
  set M := n.choose 2
  have hM_eq : (M : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    dsimp only [M]
    rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_ofNat]
  let sCard := (univ.filter fun v : Fin n ↦ x v = true).card
  let Ein : Finset (Edge n) := univ.filter fun e : Edge n ↦ x e.1.1 = true ∧ x e.1.2 = true
  let Eout : Finset (Edge n) := Einᶜ
  have hEin_card : Ein.card = sCard.choose 2 := card_cliqueEdges_eq_choose_two n x
  set r := Ein.card
  set L := Eout.card
  have hrL : r + L = M := by
    have := card_add_card_compl Ein
    simp only [r, L, Eout, M, ← card_edge]
    exact this
  have hs_real : (sCard : ℝ) ≤ 2 * k :=
    (Nat.cast_le.mpr hs).trans (Nat.floor_le (by positivity))
  have hr_le_real : (r : ℝ) ≤ 2 * k ^ 2 := by
    rw [hEin_card, Nat.choose_two_right]
    have h1 : ((sCard * (sCard - 1) / 2 : ℕ) : ℝ) ≤ (sCard : ℝ) * (sCard : ℝ) / 2 := by
      have hnat : 2 * (sCard * (sCard - 1) / 2) ≤ sCard * sCard :=
        (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
      have hcast : (2 : ℝ) * ((sCard * (sCard - 1) / 2 : ℕ) : ℝ) ≤
          (sCard : ℝ) * (sCard : ℝ) := by exact_mod_cast hnat
      linarith only [hcast]
    nlinarith only [h1, hs_real]
  have hk2_eq : k ^ 2 / (n : ℝ) = (n : ℝ) ^ (-(2 * α)) := by
    have h1 : k ^ 2 = (n : ℝ) ^ (1 - 2 * α) := by
      dsimp only [k]
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnR.le]
      congr 1; push_cast; ring
    rw [h1, ← Real.rpow_sub_one hnR.ne']
    congr 1; ring
  have hM_ge : (n : ℝ) ^ 2 / 4 ≤ (M : ℝ) := by
    rw [hM_eq]; nlinarith only [hn16]
  have hr_small : (r : ℝ) ≤ (M : ℝ) / 4 := by
    have h1 : 2 * k ^ 2 ≤ (n : ℝ) ^ 2 / 16 := by
      have hdiv : 2 * (k ^ 2 / (n : ℝ)) ≤ (n : ℝ) / 16 := by
        rw [hk2_eq]; linarith only [h16b, hn16]
      have hmul := mul_le_mul_of_nonneg_right hdiv hnR.le
      rw [mul_assoc, div_mul_cancel₀ _ hnR.ne'] at hmul
      linarith only [hmul]
    linarith only [hr_le_real, h1, hM_ge]
  have hM16 : 16 ≤ M := by
    dsimp only [M]
    rw [Nat.choose_two_right]
    have : 16 * 15 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
    omega
  have hrM : 4 * r ≤ M := by
    have : (4 * r : ℝ) ≤ (M : ℝ) := by linarith only [hr_small]
    exact_mod_cast this
  have hL4 : 4 ≤ L := by omega
  have hr_le_L2 : r + 1 ≤ L / 2 := by omega
  rw [edgeCount_fixed_x_split n x]
  have havg := edgeCount_out_avg_ge Ein hL4 hr_le_L2 hrM
  have hpref : 1 - ε / 4 ≤ 1 - ((r + 1 : ℕ) : ℝ) ^ 2 / ((L / 2 : ℕ) : ℝ) := by
    have hL2_ge : (n : ℝ) ^ 2 / 16 ≤ ((L / 2 : ℕ) : ℝ) := by
      have hL_ge : (3 : ℝ) / 4 * (M : ℝ) ≤ (L : ℝ) := by
        have : (r : ℝ) + (L : ℝ) = (M : ℝ) := by exact_mod_cast hrL
        linarith only [this, hr_small]
      have hdiv : (L : ℝ) - 1 ≤ 2 * ((L / 2 : ℕ) : ℝ) := by
        have : L ≤ 2 * (L / 2) + 1 := by omega
        have : (L : ℝ) ≤ 2 * ((L / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith only [this]
      nlinarith only [hL_ge, hM_ge, hdiv, hn16]
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ 3 * k ^ 2 := by
      push_cast; nlinarith only [hr_le_real, hk8]
    have hratio : ((r + 1 : ℕ) : ℝ) ^ 2 / ((L / 2 : ℕ) : ℝ) ≤
        256 * (n : ℝ) ^ (-(4 * α)) := by
      have hnum : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * k ^ 4 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hr1_le 2
        linarith only [this, show (3 * k ^ 2) ^ 2 = 9 * k ^ 4 by ring]
      have h4eq : k ^ 4 / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(4 * α)) := by
        calc k ^ 4 / (n : ℝ) ^ 2 = (k ^ 2 / (n : ℝ)) ^ 2 := by ring
          _ = ((n : ℝ) ^ (-(2 * α))) ^ 2 := by rw [hk2_eq]
          _ = (n : ℝ) ^ (-(2 * α) * (2 : ℕ)) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR.le]
          _ = (n : ℝ) ^ (-(4 * α)) := by congr 1; push_cast; ring
      calc ((r + 1 : ℕ) : ℝ) ^ 2 / ((L / 2 : ℕ) : ℝ)
          ≤ (9 * k ^ 4) / ((n : ℝ) ^ 2 / 16) :=
            div_le_div₀ (by positivity) hnum (by positivity) hL2_ge
        _ = 144 * (k ^ 4 / (n : ℝ) ^ 2) := by ring
        _ ≤ 256 * (n : ℝ) ^ (-(4 * α)) := by
            rw [h4eq]
            have := Real.rpow_nonneg hnR.le (-(4 * α))
            linarith only [this]
    linarith only [hratio, h256a]
  have hsqrt_ge : 2 / (Real.sqrt Real.pi * (n : ℝ)) ≤
      Real.sqrt (2 / (Real.pi * ((L : ℝ) + 2))) := by
    have hL2 : (L : ℝ) + 2 ≤ (n : ℝ) ^ 2 / 2 := by
      have hLM : (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show L ≤ M by omega)
      rw [hM_eq] at hLM
      nlinarith only [hLM, hn16]
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hL2, Real.pi_pos]
  by_cases hnn : 0 ≤ 1 - ε / 4
  · refine havg.trans' ?_
    rw [← hEin_card]
    calc (1 - ε / 4) * (r : ℝ) / (Real.sqrt Real.pi * (n : ℝ))
        = (r : ℝ) / 2 *
            ((1 - ε / 4) * (2 / (Real.sqrt Real.pi * (n : ℝ)))) := by ring
      _ ≤ (r : ℝ) / 2 *
            ((1 - ((r + 1 : ℕ) : ℝ) ^ 2 / ((L / 2 : ℕ) : ℝ)) *
              Real.sqrt (2 / (Real.pi * ((L : ℝ) + 2)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpref hsqrt_ge (by positivity) (hnn.trans hpref)) (by positivity)
  · exact (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnn) (Nat.cast_nonneg _))
      (by positivity)).trans
        (expectPMF_nonneg _ fun _ ↦ expectPMF_nonneg _ fun _ ↦ by split_ifs <;> norm_num)

private theorem bernoulli_fourth_central_moment_le (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hk1 : (1 : ℝ) ≤ (n : ℝ) * q) :
    expectPMF (bernoulliPi n q hq0 hq1)
        (fun x ↦ (((univ.filter fun v : Fin n ↦ x v = true).card : ℝ) - (n : ℝ) * q) ^ 4) ≤
      4 * ((n : ℝ) * q) ^ 2 := by
  classical
  let sCard (x : Fin n → Bool) : ℕ := (univ.filter fun v : Fin n ↦ x v = true).card
  let Y (v : Fin n) (x : Fin n → Bool) : ℝ := (if x v = true then (1 : ℝ) else 0) - q
  have hsumY (x : Fin n → Bool) : (sCard x : ℝ) - (n : ℝ) * q = ∑ v : Fin n, Y v x := by
    have hs : (sCard x : ℝ) = ∑ v : Fin n, if x v = true then (1 : ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hnq : (n : ℝ) * q = ∑ _v : Fin n, q := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hs, hnq, ← sum_sub_distrib]
  have hY_prod (f : Fin n → ℕ) :
      expectPMF (bernoulliPi n q hq0 hq1) (fun x ↦ ∏ v : Fin n, Y v x ^ f v) =
        ∏ v : Fin n, (q * (1 - q) ^ f v + (1 - q) * (-q) ^ f v) := by
    rw [expectPMF_bernoulliPi, Cslib.BitString.bernoulliAverage]
    simp_rw [Cslib.BitString.bernoulliWeight, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun v b ↦ (if b = true then q else 1 - q) *
      ((if b = true then (1 : ℝ) else 0) - q) ^ f v)]
    refine prod_congr rfl fun v _ ↦ ?_
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, zero_sub]
  have hY_single (a b c d : Fin n) :
      expectPMF (bernoulliPi n q hq0 hq1) (fun x ↦ Y a x * Y b x * Y c x * Y d x) =
        if a = b ∧ c = d ∧ a = c then q * (1 - q) ^ 4 + (1 - q) * (-q) ^ 4
        else if (a = b ∧ c = d ∧ a ≠ c) ∨ (a = c ∧ b = d ∧ a ≠ b) ∨
            (a = d ∧ b = c ∧ a ≠ b) then (q * (1 - q)) ^ 2
        else 0 := by
    let cnt (v : Fin n) : ℕ :=
      (if v = a then 1 else 0) + (if v = b then 1 else 0) +
      (if v = c then 1 else 0) + (if v = d then 1 else 0)
    have hrew (x : Fin n → Bool) : Y a x * Y b x * Y c x * Y d x =
        ∏ v : Fin n, Y v x ^ cnt v := by
      simp only [cnt, pow_add, prod_mul_distrib]
      have h1 (u : Fin n) : ∏ v : Fin n, Y v x ^ (if v = u then 1 else 0) = Y u x := by
        rw [Finset.prod_eq_single u]
        · simp
        · intro v _ hvu; simp [hvu]
        · intro h; exact False.elim (h (mem_univ u))
      rw [h1 a, h1 b, h1 c, h1 d]
    simp_rw [hrew, hY_prod]
    have hcnt0 (v : Fin n) (hv : cnt v = 0) :
        q * (1 - q) ^ cnt v + (1 - q) * (-q) ^ cnt v = 1 := by rw [hv]; ring
    have hcnt1 (v : Fin n) (hv : cnt v = 1) :
        q * (1 - q) ^ cnt v + (1 - q) * (-q) ^ cnt v = 0 := by rw [hv]; ring
    have hcnt2 (v : Fin n) (hv : cnt v = 2) :
        q * (1 - q) ^ cnt v + (1 - q) * (-q) ^ cnt v = q * (1 - q) := by rw [hv]; ring
    by_cases hall : a = b ∧ c = d ∧ a = c
    · rcases hall with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [Finset.prod_eq_single a]
      · have : cnt a = 4 := by simp [cnt]
        rw [this]
      · intro v _ hva; exact hcnt0 v (by simp [cnt, hva])
      · intro h; exact False.elim (h (mem_univ a))
    · simp only [hall, ↓reduceIte]
      by_cases hp1 : a = b ∧ c = d ∧ a ≠ c
      · rcases hp1 with ⟨rfl, rfl, hne⟩
        have hor : (a = a ∧ c = c ∧ a ≠ c) ∨ (a = c ∧ a = c ∧ a ≠ a) ∨
            (a = c ∧ a = c ∧ a ≠ a) := Or.inl ⟨rfl, rfl, hne⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hor h]
        have hpair : ∏ v : Fin n, (q * (1 - q) ^ cnt v + (1 - q) * (-q) ^ cnt v) =
            (q * (1 - q) ^ cnt a + (1 - q) * (-q) ^ cnt a) *
              (q * (1 - q) ^ cnt c + (1 - q) * (-q) ^ cnt c) := by
          rw [← prod_subset (s₁ := {a, c}) (subset_univ _)]
          · rw [prod_pair hne]
          · intro v _ hv
            simp only [mem_insert, mem_singleton, not_or] at hv
            exact hcnt0 v (by simp [cnt, hv.1, hv.2])
        rw [hpair, hcnt2 a (by simp [cnt, hne]), hcnt2 c (by simp [cnt, hne.symm]), sq]
      · by_cases hp2 : a = c ∧ b = d ∧ a ≠ b
        · rcases hp2 with ⟨rfl, rfl, hne⟩
          have hor : (a = b ∧ a = b ∧ a ≠ a) ∨ (a = a ∧ b = b ∧ a ≠ b) ∨
              (a = b ∧ b = a ∧ a ≠ b) := Or.inr (Or.inl ⟨rfl, rfl, hne⟩)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hor h]
          have hpair : ∏ v : Fin n, (q * (1 - q) ^ cnt v + (1 - q) * (-q) ^ cnt v) =
              (q * (1 - q) ^ cnt a + (1 - q) * (-q) ^ cnt a) *
                (q * (1 - q) ^ cnt b + (1 - q) * (-q) ^ cnt b) := by
            rw [← prod_subset (s₁ := {a, b}) (subset_univ _)]
            · rw [prod_pair hne]
            · intro v _ hv
              simp only [mem_insert, mem_singleton, not_or] at hv
              exact hcnt0 v (by simp [cnt, hv.1, hv.2])
          rw [hpair, hcnt2 a (by simp [cnt, hne]), hcnt2 b (by simp [cnt, hne.symm]), sq]
        · by_cases hp3 : a = d ∧ b = c ∧ a ≠ b
          · rcases hp3 with ⟨rfl, rfl, hne⟩
            have hor : (a = b ∧ b = a ∧ a ≠ b) ∨ (a = b ∧ b = a ∧ a ≠ b) ∨
                (a = a ∧ b = b ∧ a ≠ b) := Or.inr (Or.inr ⟨rfl, rfl, hne⟩)
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hor h]
            have hpair : ∏ v : Fin n, (q * (1 - q) ^ cnt v + (1 - q) * (-q) ^ cnt v) =
                (q * (1 - q) ^ cnt a + (1 - q) * (-q) ^ cnt a) *
                  (q * (1 - q) ^ cnt b + (1 - q) * (-q) ^ cnt b) := by
              rw [← prod_subset (s₁ := {a, b}) (subset_univ _)]
              · rw [prod_pair hne]
              · intro v _ hv
                simp only [mem_insert, mem_singleton, not_or] at hv
                exact hcnt0 v (by simp [cnt, hv.1, hv.2])
            rw [hpair, hcnt2 a (by simp [cnt, hne]), hcnt2 b (by simp [cnt, hne.symm]), sq]
          · simp only [hp1, hp2, hp3, or_self, ↓reduceIte]
            have hex1 : ∃ v : Fin n, cnt v = 1 := by
              by_cases hab : a = b
              · by_cases hcd : c = d
                · exfalso
                  by_cases hac : a = c
                  · exact hall ⟨hab, hcd, hac⟩
                  · exact hp1 ⟨hab, hcd, hac⟩
                · by_cases hac : a = c
                  · have hda : d ≠ a := fun h ↦ hcd (hac.symm.trans h.symm)
                    exact ⟨d, by simp [cnt, ← hab, ← hac, hda]⟩
                  · exact ⟨c, by simp [cnt, ← hab, Ne.symm hac, hcd]⟩
              · by_cases hac : a = c
                · by_cases hbd : b = d
                  · exact False.elim (hp2 ⟨hac, hbd, hab⟩)
                  · by_cases hbc : b = c
                    · exact False.elim (hab (hac.trans hbc.symm))
                    · by_cases had : a = d
                      · exact ⟨b, by simp [cnt, Ne.symm hab, ← hac, ← had]⟩
                      · exact ⟨d, by simp [cnt, Ne.symm had, Ne.symm hbd, ← hac]⟩
                · by_cases had : a = d
                  · by_cases hbc : b = c
                    · exact False.elim (hp3 ⟨had, hbc, hab⟩)
                    · exact ⟨b, by simp [cnt, Ne.symm hab, hbc, ← had]⟩
                  · exact ⟨a, by simp [cnt, hab, hac, had]⟩
            obtain ⟨v₀, hv₀⟩ := hex1
            exact prod_eq_zero (mem_univ v₀) (hcnt1 v₀ hv₀)
  have hexpand : expectPMF (bernoulliPi n q hq0 hq1) (fun x ↦ ((sCard x : ℝ) - (n : ℝ) * q) ^ 4) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        expectPMF (bernoulliPi n q hq0 hq1) (fun x ↦ Y a x * Y b x * Y c x * Y d x) := by
    have h4 (x : Fin n → Bool) : ((sCard x : ℝ) - (n : ℝ) * q) ^ 4 =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, Y a x * Y b x * Y c x * Y d x := by
      rw [hsumY x, show (∑ v : Fin n, Y v x) ^ 4 =
          (∑ a : Fin n, Y a x) * ((∑ b : Fin n, Y b x) *
            ((∑ c : Fin n, Y c x) * (∑ d : Fin n, Y d x))) by ring]
      rw [sum_mul]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [sum_mul, mul_sum, mul_sum]
      refine sum_congr rfl fun c _ ↦ ?_
      rw [mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun d _ ↦ by ring
    simp_rw [h4, expectPMF_sum]
  change expectPMF (bernoulliPi n q hq0 hq1) (fun x ↦ ((sCard x : ℝ) - (n : ℝ) * q) ^ 4) ≤ _
  rw [hexpand]
  simp_rw [hY_single]
  have hdiag_le : q * (1 - q) ^ 4 + (1 - q) * (-q) ^ 4 ≤ q := by
    have hcube : (1 - q) ^ 3 + q ^ 3 ≤ 1 := by
      have h1' : (1 - q) ^ 3 ≤ 1 - q := by
        calc (1 - q) ^ 3 = (1 - q) * (1 - q) ^ 2 := by ring
          _ ≤ (1 - q) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (by linarith))
              (by linarith)
          _ = 1 - q := mul_one _
      have h2' : q ^ 3 ≤ q := by
        calc q ^ 3 = q * q ^ 2 := by ring
          _ ≤ q * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1) hq0
          _ = q := mul_one _
      linarith
    calc q * (1 - q) ^ 4 + (1 - q) * (-q) ^ 4
        = q * (1 - q) * ((1 - q) ^ 3 + q ^ 3) := by ring
      _ ≤ q * (1 - q) * 1 := mul_le_mul_of_nonneg_left hcube (mul_nonneg hq0 (by linarith))
      _ ≤ q := by nlinarith
  have hpair_le : (q * (1 - q)) ^ 2 ≤ q ^ 2 := by
    have : q * (1 - q) ≤ q := by nlinarith
    exact pow_le_pow_left₀ (mul_nonneg hq0 (by linarith)) this 2
  have hpt_le (a b c d : Fin n) :
      (if a = b ∧ c = d ∧ a = c then q * (1 - q) ^ 4 + (1 - q) * (-q) ^ 4
        else if (a = b ∧ c = d ∧ a ≠ c) ∨ (a = c ∧ b = d ∧ a ≠ b) ∨
            (a = d ∧ b = c ∧ a ≠ b) then (q * (1 - q)) ^ 2
        else 0) ≤
      (if a = b ∧ c = d ∧ a = c then q else 0) +
      (if a = b ∧ c = d then q ^ 2 else 0) +
      (if a = c ∧ b = d then q ^ 2 else 0) +
      (if a = d ∧ b = c then q ^ 2 else 0) := by
    have h0q2 : 0 ≤ q ^ 2 := sq_nonneg q
    have hn1 : 0 ≤ if a = b ∧ c = d ∧ a = c then q else 0 := by split_ifs <;> linarith
    have hn2 : 0 ≤ if a = b ∧ c = d then q ^ 2 else 0 := by split_ifs <;> linarith
    have hn3 : 0 ≤ if a = c ∧ b = d then q ^ 2 else 0 := by split_ifs <;> linarith
    have hn4 : 0 ≤ if a = d ∧ b = c then q ^ 2 else 0 := by split_ifs <;> linarith
    by_cases h1 : a = b ∧ c = d ∧ a = c
    · rcases h1 with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte]; linarith
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (a = b ∧ c = d ∧ a ≠ c) ∨ (a = c ∧ b = d ∧ a ≠ b) ∨
          (a = d ∧ b = c ∧ a ≠ b)
      · simp only [h2, ↓reduceIte]
        rcases h2 with ⟨h2a, h2b, _⟩ | ⟨h2a, h2b, _⟩ | ⟨h2a, h2b, _⟩
        · have hge : q ^ 2 ≤ if a = b ∧ c = d then q ^ 2 else 0 := by simp [h2a, h2b]
          linarith
        · have hge : q ^ 2 ≤ if a = c ∧ b = d then q ^ 2 else 0 := by simp [h2a, h2b]
          linarith
        · have hge : q ^ 2 ≤ if a = d ∧ b = c then q ^ 2 else 0 := by simp [h2a, h2b]
          linarith
      · simp only [h2, ↓reduceIte]; linarith
  have hsum_le :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a = b ∧ c = d ∧ a = c then q * (1 - q) ^ 4 + (1 - q) * (-q) ^ 4
        else if (a = b ∧ c = d ∧ a ≠ c) ∨ (a = c ∧ b = d ∧ a ≠ b) ∨
            (a = d ∧ b = c ∧ a ≠ b) then (q * (1 - q)) ^ 2
        else 0) ≤
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a = b ∧ c = d ∧ a = c then q else 0) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a = b ∧ c = d then q ^ 2 else 0) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a = c ∧ b = d then q ^ 2 else 0) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a = d ∧ b = c then q ^ 2 else 0) := by
    simp_rw [← sum_add_distrib]
    exact sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ sum_le_sum fun c _ ↦ sum_le_sum fun d _ ↦
      hpt_le a b c d
  have hs1 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a = b ∧ c = d ∧ a = c then q else 0) = (n : ℝ) * q := by
    have hinner (a : Fin n) : (∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a = b ∧ c = d ∧ a = c then q else 0) = q := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro d _ hda; simp [Ne.symm hda]
          · intro h; exact False.elim (h (mem_univ _))
        · intro c _ hca; exact sum_eq_zero fun d _ ↦ by simp [Ne.symm hca]
        · intro h; exact False.elim (h (mem_univ _))
      · intro b _ hba; exact sum_eq_zero fun c _ ↦ sum_eq_zero fun d _ ↦ by simp [Ne.symm hba]
      · intro h; exact False.elim (h (mem_univ _))
    simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs2 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a = b ∧ c = d then q ^ 2 else 0) = ((n : ℝ) * q) ^ 2 := by
    have hinner (a : Fin n) : (∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a = b ∧ c = d then q ^ 2 else 0) = (n : ℝ) * q ^ 2 := by
      rw [Finset.sum_eq_single a]
      · simp only [true_and, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      · intro b _ hba; exact sum_eq_zero fun c _ ↦ sum_eq_zero fun d _ ↦ by simp [Ne.symm hba]
      · intro h; exact False.elim (h (mem_univ _))
    simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hs3 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a = c ∧ b = d then q ^ 2 else 0) = ((n : ℝ) * q) ^ 2 := by
    have hinner (a : Fin n) : (∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a = c ∧ b = d then q ^ 2 else 0) = (n : ℝ) * q ^ 2 := by
      have hinner2 (b : Fin n) : (∑ c : Fin n, ∑ d : Fin n,
          if a = c ∧ b = d then q ^ 2 else 0) = q ^ 2 := by
        rw [Finset.sum_eq_single a]
        · simp only [true_and, sum_ite_eq, mem_univ, ↓reduceIte]
        · intro c _ hca; exact sum_eq_zero fun d _ ↦ by simp [Ne.symm hca]
        · intro h; exact False.elim (h (mem_univ _))
      simp_rw [hinner2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hs4 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a = d ∧ b = c then q ^ 2 else 0) = ((n : ℝ) * q) ^ 2 := by
    have hinner (a : Fin n) : (∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a = d ∧ b = c then q ^ 2 else 0) = (n : ℝ) * q ^ 2 := by
      have hinner2 (b : Fin n) : (∑ c : Fin n, ∑ d : Fin n,
          if a = d ∧ b = c then q ^ 2 else 0) = q ^ 2 := by
        rw [Finset.sum_eq_single b]
        · simp only [and_true, sum_ite_eq, mem_univ, ↓reduceIte]
        · intro c _ hcb; exact sum_eq_zero fun d _ ↦ by simp [Ne.symm hcb]
        · intro h; exact False.elim (h (mem_univ _))
      simp_rw [hinner2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hs1, hs2, hs3, hs4] at hsum_le
  nlinarith

/-- **Optimality Remark for Edge-Counting** (`intro.tex:96-98`): for any $\alpha \in (0, 1/2)$ with
$k = n^{1/2 - \alpha}$, the uniform strict PPT distinguisher `edgeCountTest` (`isPPT_edgeCountTest`)
achieves distinguishing advantage at least $(1 - o_n(1)) \cdot \frac{k^2}{\sqrt{\pi}\, n}$,
matching `cor:ldlr-value` up to a $1 + o_n(1)$ factor. -/
theorem remark_edge_count_optimality {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    IsPPT encBool edgeCountTest ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) ≤
        algAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
          (runDistinguisher edgeCountTest n) := by
  refine ⟨isPPT_edgeCountTest, fun ε hε ↦ ?_⟩
  have hterm2_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * α))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * α)).comp tendsto_natCast_atTop_atTop
  have hk_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2 - α)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < (1 : ℝ) / 2 - α)).comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ n : ℕ in atTop, 256 * (n : ℝ) ^ (-(4 * α)) ≤ ε / 4 := by
    have h0 : Tendsto (fun n : ℕ ↦ 256 * (n : ℝ) ^ (-(4 * α))) atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 4 * α)).comp
        tendsto_natCast_atTop_atTop).const_mul (256 : ℝ)
    exact (h0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).mono fun _ h ↦ h.le
  have hev2 : ∀ᶠ n : ℕ in atTop, (16 : ℝ) / ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2 ≤ ε / 4 := by
    have hk2_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hk_tend
    have h0 : Tendsto (fun n : ℕ ↦ (16 : ℝ) / ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ^ 2) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hk2_tend
    exact (h0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).mono fun _ h ↦ h.le
  have hev3 : ∀ᶠ n : ℕ in atTop, 16 * (n : ℝ) ^ (-(2 * α)) ≤ 1 / 2 := by
    have h0 : Tendsto (fun n : ℕ ↦ 16 * (n : ℝ) ^ (-(2 * α))) atTop (nhds 0) := by
      simpa using hterm2_tend.const_mul (16 : ℝ)
    exact (h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have hev4 : ∀ᶠ n : ℕ in atTop, (8 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - α) :=
    hk_tend.eventually (eventually_ge_atTop 8)
  have hev5 : ∀ᶠ n : ℕ in atTop, (1 - ε / 4) * (1 - ε / 2) ≥ 1 - ε :=
    Eventually.of_forall fun _ ↦ by
      rcases le_or_gt 1 ε with h1 | h1
      · linarith [sq_nonneg ε]
      · nlinarith [sq_nonneg ε]
  have hev6 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n : ℝ) ≤ ε / 4 := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (h0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).mono fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop 16, hev1, hev2, hev3, hev4, hev5, hev6]
    with n hn h256a h16k2 h16b hk8 hprod h1n
  classical
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  set k : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2 - α)
  set q : ℝ := k / (n : ℝ)
  have hk0 : 0 < k := Real.rpow_pos_of_pos hnR _
  have hkn : k ≤ (n : ℝ) := by
    calc k ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = (n : ℝ) := Real.rpow_one _
  have hq0 : 0 ≤ q := div_nonneg hk0.le hnR.le
  have hq1 : q ≤ 1 := (div_le_one hnR).mpr hkn
  rw [plantedCliqueK_eq (by omega) hk0.le hkn, algAdv_eq_two_mul_abs_sub]
  have hacc_rew (P : PMF (GraphBits n)) :
      (P.bind (runDistinguisher edgeCountTest n) true).toReal =
        expectPMF P fun G ↦
          if n.choose 2 < 2 * (univ.filter fun e : Edge n ↦ G e =
            true).card then (1 : ℝ) else 0 := by
    rw [Cslib.Probability.PMF.bind_apply_toReal, expectPMF_eq_sum]
    refine sum_congr rfl fun G _ ↦ ?_
    congr 1
    rw [runDistinguisher_edgeCountTest_eq]
    by_cases h : n.choose 2 < 2 * (univ.filter fun e : Edge n ↦ G e = true).card
    · simp [h]
    · simp [h]
  rw [hacc_rew, hacc_rew]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 2))
  have hplanted_exp :
      expectPMF (plantedClique n q hq0 hq1)
          (fun G ↦ if n.choose 2 < 2 * (univ.filter fun e : Edge n ↦ G e = true).card
            then (1 : ℝ) else 0) -
        expectPMF (erdosRenyi n)
          (fun G ↦ if n.choose 2 < 2 * (univ.filter fun e : Edge n ↦ G e = true).card
            then (1 : ℝ) else 0) =
      expectPMF (bernoulliPi n q hq0 hq1) fun x ↦
        expectPMF (erdosRenyi n) fun G ↦
          (if n.choose 2 < 2 * (univ.filter fun e : Edge n ↦ plantClique x G e = true).card
            then (1 : ℝ) else 0) -
          (if n.choose 2 < 2 * (univ.filter fun e : Edge n ↦ G e = true).card
            then (1 : ℝ) else 0) := by
    rw [plantedClique_eq_bind, expectPMF_bind]
    have hconst : expectPMF (erdosRenyi n)
          (fun G ↦ if n.choose 2 < 2 * (univ.filter fun e : Edge n ↦ G e = true).card
            then (1 : ℝ) else 0) =
        expectPMF (bernoulliPi n q hq0 hq1) fun _ ↦
          expectPMF (erdosRenyi n)
            (fun G ↦ if n.choose 2 < 2 * (univ.filter fun e : Edge n ↦ G e = true).card
              then (1 : ℝ) else 0) := (expectPMF_const _ _).symm
    rw [hconst, ← expectPMF_sub]
    refine sum_congr rfl fun x _ ↦ ?_
    congr 1
    dsimp only
    rw [expectPMF_map, ← expectPMF_sub]
  rw [hplanted_exp]
  set M := n.choose 2
  have hM_eq : (M : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    dsimp only [M]
    rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_ofNat]
  have hx_nonneg (x : Fin n → Bool) :
      0 ≤ expectPMF (erdosRenyi n) fun G ↦
        (if M < 2 * (univ.filter fun e : Edge n ↦ plantClique x G e = true).card
          then (1 : ℝ) else 0) -
        (if M < 2 * (univ.filter fun e : Edge n ↦ G e = true).card then (1 : ℝ) else 0) := by
    refine expectPMF_nonneg _ fun G ↦ ?_
    have hsub : (univ.filter fun e : Edge n ↦ G e = true) ⊆
        (univ.filter fun e : Edge n ↦ plantClique x G e = true) := fun e he ↦ by
      rw [mem_filter] at he ⊢
      exact ⟨mem_univ _, by simp [plantClique_eq_or, he.2]⟩
    have hcard := card_le_card hsub
    split_ifs with h1 h2 h2
    · linarith
    · norm_num
    · omega
    · linarith
  let sCard (x : Fin n → Bool) : ℕ := (univ.filter fun v : Fin n ↦ x v = true).card
  set sMax : ℕ := Nat.floor (2 * k)
  have htrunc : expectPMF (bernoulliPi n q hq0 hq1)
        (fun x ↦ if sCard x ≤ sMax then
          (1 - ε / 4) * ((sCard x).choose 2 : ℝ) / (Real.sqrt Real.pi * (n : ℝ)) else 0) ≤
      expectPMF (bernoulliPi n q hq0 hq1) (fun x ↦
        expectPMF (erdosRenyi n) fun G ↦
          (if M < 2 * (univ.filter fun e : Edge n ↦ plantClique x G e = true).card
            then (1 : ℝ) else 0) -
          (if M < 2 * (univ.filter fun e : Edge n ↦ G e = true).card then (1 : ℝ) else 0)) := by
    refine expectPMF_mono _ fun x ↦ ?_
    by_cases hs : sCard x ≤ sMax
    · simp only [hs, ↓reduceIte]
      exact edgeCount_fixed_x_gap_ge hn h256a h16b hk8 x hs
    · simp only [hs, ↓reduceIte]; exact hx_nonneg x
  have hmean_ch : expectPMF (bernoulliPi n q hq0 hq1) (fun x ↦ ((sCard x).choose 2 : ℝ)) =
      (n.choose 2 : ℝ) * q ^ 2 := by
    have hpt (x : Fin n → Bool) : ((sCard x).choose 2 : ℝ) =
        ∑ e : Edge n, if x e.1.1 = true ∧ x e.1.2 = true then (1 : ℝ) else 0 := by
      rw [← sum_filter, sum_const, card_cliqueEdges_eq_choose_two n x, nsmul_eq_mul, mul_one]
    simp_rw [hpt, expectPMF_sum]
    have hedge_exp (e : Edge n) :
        expectPMF (bernoulliPi n q hq0 hq1)
          (fun x ↦ if x e.1.1 = true ∧ x e.1.2 = true then (1 : ℝ) else 0) = q ^ 2 := by
      have h1 := expectPMF_bernoulliPi_indicator_all n hq0 hq1 ({e.1.1, e.1.2} : Finset (Fin n))
      rw [card_pair e.2.ne] at h1
      rw [← h1]
      congr 1; funext x
      simp
    simp_rw [hedge_exp, sum_const, card_univ, card_edge, nsmul_eq_mul]
  have h4th : expectPMF (bernoulliPi n q hq0 hq1) (fun x ↦ ((sCard x : ℝ) - k) ^ 4) ≤
      4 * k ^ 2 := by
    have hnq_eq : (n : ℝ) * q = k := mul_div_cancel₀ k hnR.ne'
    simpa [hnq_eq, sCard] using
      bernoulli_fourth_central_moment_le n hq0 hq1 (by linarith : (1 : ℝ) ≤ (n : ℝ) * q)
  -- Tail bound: `𝔼[C(sCard x, 2) · 1_{sCard x > sMax}] ≤ 8`.
  have htail_ch : expectPMF (bernoulliPi n q hq0 hq1)
        (fun x ↦ if sCard x ≤ sMax then (0 : ℝ) else ((sCard x).choose 2 : ℝ)) ≤ 8 := by
    have hpt (x : Fin n → Bool) :
        (if sCard x ≤ sMax then (0 : ℝ) else ((sCard x).choose 2 : ℝ)) ≤
          (2 / k ^ 2) * ((sCard x : ℝ) - k) ^ 4 := by
      by_cases hs : sCard x ≤ sMax
      · simp only [hs, ↓reduceIte]; positivity
      · simp only [hs, ↓reduceIte]
        have hs_gt : 2 * k < (sCard x : ℝ) := by
          have h1 : sMax + 1 ≤ sCard x := by omega
          have h2 : 2 * k < (sMax : ℝ) + 1 := Nat.lt_floor_add_one (2 * k)
          have h3 : ((sMax : ℝ) + 1) ≤ (sCard x : ℝ) := by exact_mod_cast h1
          linarith
        have hch_le : ((sCard x).choose 2 : ℝ) ≤ (sCard x : ℝ) ^ 2 / 2 := by
          rw [Nat.choose_two_right]
          have hnat : 2 * (sCard x * (sCard x - 1) / 2) ≤ sCard x * sCard x :=
            (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
          have hcast : (2 : ℝ) * ((sCard x * (sCard x - 1) / 2 : ℕ) : ℝ) ≤
              (sCard x : ℝ) * (sCard x : ℝ) := by exact_mod_cast hnat
          linarith [show (sCard x : ℝ) ^ 2 = (sCard x : ℝ) * (sCard x : ℝ) by ring]
        have hdiff_gt : k < (sCard x : ℝ) - k := by linarith
        have hs_le2 : (sCard x : ℝ) ≤ 2 * ((sCard x : ℝ) - k) := by linarith
        have hsq1 : (sCard x : ℝ) ^ 2 ≤ 4 * ((sCard x : ℝ) - k) ^ 2 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le2 2
          linarith [show (2 * ((sCard x : ℝ) - k)) ^ 2 = 4 * ((sCard x : ℝ) - k) ^ 2 by ring]
        have hsq2 : k ^ 2 ≤ ((sCard x : ℝ) - k) ^ 2 :=
          pow_le_pow_left₀ hk0.le hdiff_gt.le 2
        have hmul : (sCard x : ℝ) ^ 2 * k ^ 2 ≤ 4 * ((sCard x : ℝ) - k) ^ 4 := by
          have := mul_le_mul hsq1 hsq2 (sq_nonneg k) (by positivity)
          linarith [show 4 * ((sCard x : ℝ) - k) ^ 2 * ((sCard x : ℝ) - k) ^ 2 =
            4 * ((sCard x : ℝ) - k) ^ 4 by ring]
        have hdiv : (sCard x : ℝ) ^ 2 / 2 ≤ (2 / k ^ 2) * ((sCard x : ℝ) - k) ^ 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hk0)]
          linarith
        exact hch_le.trans hdiv
    calc expectPMF (bernoulliPi n q hq0 hq1)
            (fun x ↦ if sCard x ≤ sMax then (0 : ℝ) else ((sCard x).choose 2 : ℝ))
        ≤ expectPMF (bernoulliPi n q hq0 hq1)
            (fun x ↦ (2 / k ^ 2) * ((sCard x : ℝ) - k) ^ 4) := expectPMF_mono _ hpt
      _ = (2 / k ^ 2) * expectPMF (bernoulliPi n q hq0 hq1)
            (fun x ↦ ((sCard x : ℝ) - k) ^ 4) := expectPMF_const_mul _ _ _
      _ ≤ (2 / k ^ 2) * (4 * k ^ 2) := mul_le_mul_of_nonneg_left h4th (by positivity)
      _ = 8 := by field_simp [hk0.ne']; ring
  -- Combine `hmean_ch` and `htail_ch` to finish `remark_edge_count_optimality`.
  have htrunc_ch : (1 - ε / 2) * (k ^ 2 / 2) ≤
      expectPMF (bernoulliPi n q hq0 hq1)
        (fun x ↦ if sCard x ≤ sMax then ((sCard x).choose 2 : ℝ) else 0) := by
    have hsplit : expectPMF (bernoulliPi n q hq0 hq1)
          (fun x ↦ if sCard x ≤ sMax then ((sCard x).choose 2 : ℝ) else 0) +
        expectPMF (bernoulliPi n q hq0 hq1)
          (fun x ↦ if sCard x ≤ sMax then (0 : ℝ) else ((sCard x).choose 2 : ℝ)) =
        expectPMF (bernoulliPi n q hq0 hq1) (fun x ↦ ((sCard x).choose 2 : ℝ)) := by
      rw [← expectPMF_add]
      congr 1; funext x; split_ifs <;> ring
    have hch_q2 : (n.choose 2 : ℝ) * q ^ 2 = ((n : ℝ) - 1) / (n : ℝ) * (k ^ 2 / 2) := by
      rw [show (n.choose 2 : ℝ) = (M : ℝ) from rfl, hM_eq]
      dsimp only [q]; field_simp [hnR.ne']
    have h1n' : 1 - ε / 4 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      have : ((n : ℝ) - 1) / (n : ℝ) = 1 - 1 / (n : ℝ) := by field_simp [hnR.ne']
      linarith
    have h8_le : 8 ≤ (ε / 4) * (k ^ 2 / 2) := by
      have := mul_le_mul_of_nonneg_right h16k2 (sq_nonneg k)
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hk0).ne'] at this
      linarith
    have h1 : (1 - ε / 4) * (k ^ 2 / 2) ≤ (n.choose 2 : ℝ) * q ^ 2 := by
      rw [hch_q2]
      exact mul_le_mul_of_nonneg_right h1n' (by positivity)
    linarith
  have hfactor : expectPMF (bernoulliPi n q hq0 hq1)
        (fun x ↦ if sCard x ≤ sMax then
          (1 - ε / 4) * ((sCard x).choose 2 : ℝ) / (Real.sqrt Real.pi * (n : ℝ)) else 0) =
      ((1 - ε / 4) / (Real.sqrt Real.pi * (n : ℝ))) *
        expectPMF (bernoulliPi n q hq0 hq1)
          (fun x ↦ if sCard x ≤ sMax then ((sCard x).choose 2 : ℝ) else 0) := by
    rw [← expectPMF_const_mul]
    congr 1; funext x; split_ifs <;> ring
  rw [hfactor] at htrunc
  by_cases hε1 : 1 ≤ ε
  · have hnonneg : 0 ≤ 2 * expectPMF (bernoulliPi n q hq0 hq1) (fun x ↦
        expectPMF (erdosRenyi n) fun G ↦
          (if M < 2 * (univ.filter fun e : Edge n ↦ plantClique x G e = true).card
            then (1 : ℝ) else 0) -
          (if M < 2 * (univ.filter fun e : Edge n ↦ G e = true).card then (1 : ℝ) else 0)) :=
      mul_nonneg (by norm_num) (expectPMF_nonneg _ hx_nonneg)
    have hnonpos : (1 - ε) * (k ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  · have h14 : 0 ≤ 1 - ε / 4 := by linarith
    have hmul := mul_le_mul_of_nonneg_left htrunc_ch
      (div_nonneg h14 (by positivity : 0 ≤ Real.sqrt Real.pi * (n : ℝ)))
    have h2mul := mul_le_mul_of_nonneg_left (hmul.trans htrunc) (by norm_num : (0 : ℝ) ≤ 2)
    have hcomb : (1 - ε) * (k ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) ≤
        2 * ((1 - ε / 4) / (Real.sqrt Real.pi * (n : ℝ)) * ((1 - ε / 2) * (k ^ 2 / 2))) := by
      have heq : 2 * ((1 - ε / 4) / (Real.sqrt Real.pi * (n : ℝ)) * ((1 - ε / 2) * (k ^ 2 / 2))) =
          ((1 - ε / 4) * (1 - ε / 2)) * (k ^ 2 / (Real.sqrt Real.pi * (n : ℝ))) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hprod (by positivity)
    exact hcomb.trans h2mul

end SymmetrizationAndEdgeCount

end Papers.arxiv_2505_01990
