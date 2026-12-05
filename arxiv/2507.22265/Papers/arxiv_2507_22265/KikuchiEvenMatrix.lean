module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xin Lyu, Weiqiang
   Yuan, "Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the
   Odd-Locality Case", arXiv:2507.22265, https://arxiv.org/abs/2507.22265. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22265.Defs
public import Papers.arxiv_2507_22265.SpectralTrace
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even-Arity Kikuchi Matrices and Closed-Walk Trace Moment Bounds

Formalizes Section 4.1 (`main.tex:467-558`) and the even-arity cases of Section 4.3
(`main.tex:620-644`):

- Construction of the level-`r` Kikuchi matrix `A` and reweighted matrix `B = Γ^{-1/2} A Γ^{-1/2}`
  for weighted/unweighted even-arity `k`-XOR schemes on multi-hypergraphs.
- Exact quadratic-form identity `(x^{⊙ r})^T A (x^{⊙ r}) = binom(k, k/2) binom(n-k, r-k/2) m ψ(x)`
  and reweighted upper bound `val(ψ) ≤ 2 ‖B‖_{2 → 2}`.
- Exact walk-counting trace moment bound under `ℓ`-wise `η`-biased distributions
  `E[trace (B ^ (2 p))] ≤ binom(n, r) * (4 p / d) ^ p + η * binom(n, r)`.
- **Lemma 4.1** (`lemma: spectral bound for random b even`, `main.tex:517-522`),
  **Theorem 8** (`thm: refute semi random xor smaller independence`, `main.tex:444-446`), and
  the even-arity cases of **Theorem 7** (`thm: refute semi random xor`, `main.tex:431-441`) and
  **Theorem 9** (`thm: refute semi random xor almost independence`, `main.tex:457-459`), with
  deterministic trace-power certification.
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Matrix Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators

/-! ### Level-`r` Even-Arity Kikuchi Graph and Matrix (`main.tex:471-509`) -/

/-- Vertices of the level-`r` Kikuchi graph over `Fin n`: all `r`-subsets of `Fin n`. -/
abbrev KikuchiVert (n r : ℕ) : Type := {S : Finset (Fin n) // #S = r}

/-- Cardinality of `KikuchiVert n r` equals `n.choose r`. -/
theorem card_kikuchiVert (n r : ℕ) : Fintype.card (KikuchiVert n r) = n.choose r := by
  have h1 : Fintype.card (KikuchiVert n r) =
      #((univ : Finset (Fin n)).powersetCard r) := by
    rw [Fintype.card_subtype]
    congr 1
    ext S
    simp [mem_powersetCard]
  rw [h1, card_powersetCard, card_univ, Fintype.card_fin]

/-- Multiplicity `binom(2q, q) * binom(n - 2q, r - q)` of pairs `(S, T)` per `(2q)`-edge in the
level-`r` Kikuchi graph (`main.tex:479`). -/
def evenKikuchiMult (n r q : ℕ) : ℕ :=
  (2 * q).choose q * (n - 2 * q).choose (r - q)

/-- Formula for `evenKikuchiMult`. -/
theorem evenKikuchiMult_eq (n r q : ℕ) :
    evenKikuchiMult n r q = (2 * q).choose q * (n - 2 * q).choose (r - q) := by
  rfl

/-- Positivity of `evenKikuchiMult n r q` whenever `q ≤ r` and `r + q ≤ n`. -/
theorem evenKikuchiMult_pos {n r q : ℕ} (hqr : q ≤ r) (hrn : r + q ≤ n) :
    0 < evenKikuchiMult n r q :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-- Symmetric-difference cardinality criterion: for `#S = r` and `#e = 2 * q`,
`#(symmDiff S e) = r` iff `#(S ∩ e) = q`. -/
theorem card_symmDiff_eq_iff {n r q : ℕ} {S e : Finset (Fin n)} (hS : #S = r)
    (he : #e = 2 * q) : #(symmDiff S e) = r ↔ #(S ∩ e) = q := by
  have hsd : #(symmDiff S e) + 2 * #(S ∩ e) = #S + #e := by
    have hdisj : Disjoint (S \ e) (e \ S) := disjoint_sdiff_sdiff
    have h1 : #(symmDiff S e) = #(S \ e) + #(e \ S) := by
      rw [Finset.symmDiff_def, card_union_of_disjoint hdisj]
    have h2 : #(S \ e) + #(S ∩ e) = #S := card_sdiff_add_card_inter S e
    have h3 : #(e \ S) + #(e ∩ S) = #e := card_sdiff_add_card_inter e S
    rw [inter_comm] at h3
    omega
  omega

/-- Exact count of `r`-subsets `S` having `#(S ∩ e) = q` for a fixed `(2q)`-subset `e`
(`main.tex:481`, requiring `q ≤ r`). -/
theorem card_kikuchiVert_inter_eq {n r q : ℕ} (hqr : q ≤ r) {e : Finset (Fin n)}
    (he : #e = 2 * q) :
    #{S : KikuchiVert n r | #(S.1 ∩ e) = q} = evenKikuchiMult n r q := by
  classical
  let L := e.powersetCard q
  let R := eᶜ.powersetCard (r - q)
  have hcardLR : #(L ×ˢ R) = evenKikuchiMult n r q := by
    rw [card_product, card_powersetCard, card_powersetCard, he, card_compl, Fintype.card_fin, he]
    rfl
  rw [← hcardLR]
  refine Finset.card_bij (fun (S : KikuchiVert n r) _ ↦ (S.1 ∩ e, S.1 \ e)) ?_ ?_ ?_
  · intro S hS
    have hq : #(S.1 ∩ e) = q := (mem_filter.mp hS).2
    have hrem : #(S.1 \ e) = r - q := by
      have := card_sdiff_add_card_inter S.1 e
      rw [S.2, hq] at this
      omega
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hq⟩,
      mem_powersetCard.mpr ⟨?_, hrem⟩⟩
    intro x hx
    exact mem_compl.mpr (mem_sdiff.mp hx).2
  · intro S₁ _ S₂ _ hEq
    apply Subtype.ext
    have h1 : S₁.1 ∩ e = S₂.1 ∩ e := congrArg Prod.fst hEq
    have h2 : S₁.1 \ e = S₂.1 \ e := congrArg Prod.snd hEq
    rw [← sdiff_union_inter S₁.1 e, ← sdiff_union_inter S₂.1 e, h1, h2]
  · intro p hp
    rcases mem_product.mp hp with ⟨hA, hB⟩
    rcases mem_powersetCard.mp hA with ⟨hAe, hAq⟩
    rcases mem_powersetCard.mp hB with ⟨hBe, hBrq⟩
    have hdisj : Disjoint p.1 p.2 := by
      rw [disjoint_left]
      intro x hx1 hx2
      exact (mem_compl.mp (hBe hx2)) (hAe hx1)
    have hcardU : #(p.1 ∪ p.2) = r := by
      rw [card_union_of_disjoint hdisj, hAq, hBrq]
      omega
    have hinter : (p.1 ∪ p.2) ∩ e = p.1 := by
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxe⟩
        · exact hx1
        · exact absurd hxe (mem_compl.mp (hBe hx2))
      · intro hx1
        exact ⟨Or.inl hx1, hAe hx1⟩
    have hsdiff : (p.1 ∪ p.2) \ e = p.2 := by
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxe⟩
        · exact absurd (hAe hx1) hxe
        · exact hx2
      · intro hx2
        exact ⟨Or.inr hx2, mem_compl.mp (hBe hx2)⟩
    refine ⟨⟨p.1 ∪ p.2, hcardU⟩, mem_filter.mpr ⟨mem_univ _, by rw [hinter, hAq]⟩, ?_⟩
    exact Prod.ext hinter hsdiff

/-- Level-`r` signed Kikuchi matrix `A` for a weighted `(2q)`-XOR scheme `ψ` and signing `b`
(`main.tex:473`). -/
noncomputable def evenKikuchiMatrix {q n m : ℕ} (ψ : WeightedKXORScheme (2 * q) n m) (r : ℕ)
    (b : Fin m → Bool) : Matrix (KikuchiVert n r) (KikuchiVert n r) ℝ :=
  Matrix.of fun S T ↦
    ∑ c : Fin m,
      if symmDiff S.1 T.1 = ψ.hypergraph.edges c then ψ.weights c * signVal (b c) else 0

/-- The level-`r` Kikuchi matrix is real symmetric (`IsHermitian`). -/
theorem evenKikuchiMatrix_isHermitian {q n m : ℕ} (ψ : WeightedKXORScheme (2 * q) n m) (r : ℕ)
    (b : Fin m → Bool) : (evenKikuchiMatrix ψ r b).IsHermitian := by
  ext S T
  simp only [conjTranspose_apply, star_trivial, evenKikuchiMatrix, of_apply, symmDiff_comm S.1 T.1]

/-- Vertex degree `D_{S, S}` in the level-`r` Kikuchi graph (`main.tex:494`): number of
hyperedges `c : Fin m` incident to `S`. -/
def evenKikuchiDeg {q n m : ℕ} (H : UniformMultiHypergraph (2 * q) n m) (r : ℕ)
    (S : KikuchiVert n r) : ℕ :=
  #{c : Fin m | #(S.1 ∩ H.edges c) = q}

/-- Average degree `d = m * evenKikuchiMult n r q / n.choose r` of the level-`r` Kikuchi graph
(`main.tex:490`). -/
noncomputable def evenKikuchiAvgDeg (n m r q : ℕ) : ℝ :=
  (m : ℝ) * (evenKikuchiMult n r q : ℝ) / (n.choose r : ℝ)

/-- Formula for `evenKikuchiAvgDeg`. -/
theorem evenKikuchiAvgDeg_eq (n m r q : ℕ) :
    evenKikuchiAvgDeg n m r q = (m : ℝ) * (evenKikuchiMult n r q : ℝ) / (n.choose r : ℝ) := by
  rfl

/-- Positivity of the average degree `d` when `0 < m`, `q ≤ r`, and `r + q ≤ n`. -/
theorem evenKikuchiAvgDeg_pos {n m r q : ℕ} (hm : 0 < m) (hqr : q ≤ r) (hrn : r + q ≤ n) :
    0 < evenKikuchiAvgDeg n m r q := by
  unfold evenKikuchiAvgDeg
  have h1 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (0 : ℝ) < evenKikuchiMult n r q := by exact_mod_cast evenKikuchiMult_pos hqr hrn
  have h3 : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos (by omega : r ≤ n)
  positivity

/-- Sum of vertex degrees in the level-`r` Kikuchi graph equals `m * evenKikuchiMult n r q`
(`main.tex:494`). -/
theorem sum_evenKikuchiDeg {q n m r : ℕ} (hqr : q ≤ r)
    (H : UniformMultiHypergraph (2 * q) n m) :
    ∑ S : KikuchiVert n r, (evenKikuchiDeg H r S : ℝ) =
      (m : ℝ) * (evenKikuchiMult n r q : ℝ) := by
  have hnat : ∑ S : KikuchiVert n r, evenKikuchiDeg H r S = m * evenKikuchiMult n r q := by
    simp only [evenKikuchiDeg, card_filter]
    rw [sum_comm]
    have hinner : ∀ c : Fin m,
        (∑ S : KikuchiVert n r, if #(S.1 ∩ H.edges c) = q then 1 else 0) =
          evenKikuchiMult n r q := by
      intro c
      rw [← card_filter]
      exact card_kikuchiVert_inter_eq hqr (H.card_eq c)
    simp [hinner]
  exact_mod_cast hnat

/-- Diagonal weight `γ_S = D_{S,S} + d` of `Γ = D + d * I` (`main.tex:494`). -/
noncomputable def evenKikuchiGamma {q n m : ℕ} (H : UniformMultiHypergraph (2 * q) n m) (r : ℕ)
    (S : KikuchiVert n r) : ℝ :=
  (evenKikuchiDeg H r S : ℝ) + evenKikuchiAvgDeg n m r q

/-- Positivity of `evenKikuchiGamma`. -/
theorem evenKikuchiGamma_pos {q n m r : ℕ} (hm : 0 < m) (hqr : q ≤ r) (hrn : r + q ≤ n)
    (H : UniformMultiHypergraph (2 * q) n m) (S : KikuchiVert n r) :
    0 < evenKikuchiGamma H r S := by
  unfold evenKikuchiGamma
  have h1 : (0 : ℝ) ≤ evenKikuchiDeg H r S := Nat.cast_nonneg _
  have h2 := evenKikuchiAvgDeg_pos hm hqr hrn
  linarith

/-- Trace of `Γ = D + d * I` equals `2 * m * evenKikuchiMult n r q` (`main.tex:500`). -/
theorem sum_evenKikuchiGamma {q n m r : ℕ} (hqr : q ≤ r) (hrn : r ≤ n)
    (H : UniformMultiHypergraph (2 * q) n m) :
    ∑ S : KikuchiVert n r, evenKikuchiGamma H r S =
      2 * (m : ℝ) * (evenKikuchiMult n r q : ℝ) := by
  unfold evenKikuchiGamma
  rw [sum_add_distrib, sum_evenKikuchiDeg hqr H, sum_const, card_univ, card_kikuchiVert,
    nsmul_eq_mul]
  unfold evenKikuchiAvgDeg
  have hpos : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrn).ne'
  field_simp
  ring

/-- Reweighted level-`r` Kikuchi matrix `B = Γ^{-1/2} A Γ^{-1/2}` (`main.tex:496`). -/
noncomputable def evenKikuchiReweighted {q n m : ℕ} (ψ : WeightedKXORScheme (2 * q) n m) (r : ℕ)
    (b : Fin m → Bool) : Matrix (KikuchiVert n r) (KikuchiVert n r) ℝ :=
  reweightMatrix (evenKikuchiGamma ψ.hypergraph r) (evenKikuchiMatrix ψ r b)

/-- Formula for `evenKikuchiReweighted`. -/
theorem evenKikuchiReweighted_eq {q n m : ℕ} (ψ : WeightedKXORScheme (2 * q) n m) (r : ℕ)
    (b : Fin m → Bool) :
    evenKikuchiReweighted ψ r b =
      reweightMatrix (evenKikuchiGamma ψ.hypergraph r) (evenKikuchiMatrix ψ r b) := by
  rfl

/-- The reweighted Kikuchi matrix `B` is real symmetric. -/
theorem evenKikuchiReweighted_isHermitian {q n m : ℕ} (ψ : WeightedKXORScheme (2 * q) n m) (r : ℕ)
    (b : Fin m → Bool) : (evenKikuchiReweighted ψ r b).IsHermitian :=
  reweightMatrix_isHermitian (evenKikuchiMatrix_isHermitian ψ r b)

/-- Tensorized assignment vector `x^{⊙ r}_S = χ_S(x)` (`main.tex:477`). -/
noncomputable def evenTensorVec {n r : ℕ} (x : Fin n → Bool) : KikuchiVert n r → ℝ :=
  fun S ↦ chi ℝ S.1 x

/-- **Quadratic-form identity (`equ: kikuchi form to xor value even form 1`, `main.tex:479`)**:
`(x^{⊙ r})ᵀ A (x^{⊙ r}) = binom(k, k/2) * binom(n - k, r - k/2) * m * ψ(x)`. -/
theorem evenKikuchi_quadForm {q n m r : ℕ} (hm : 0 < m) (hqr : q ≤ r)
    (ψ : WeightedKXORScheme (2 * q) n m) (b : Fin m → Bool) (x : Fin n → Bool) :
    evenTensorVec x ⬝ᵥ (evenKikuchiMatrix ψ r b *ᵥ evenTensorVec x) =
      (evenKikuchiMult n r q : ℝ) * (m : ℝ) * ψ.eval b x := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [WeightedKXORScheme.eval_eq_sum_div]
  unfold evenKikuchiMatrix evenTensorVec
  rw [mul_assoc, mul_div_cancel₀ _ hmR, mul_sum]
  simp only [dotProduct, mulVec, of_apply, mul_sum, sum_mul]
  calc ∑ S : KikuchiVert n r, ∑ T : KikuchiVert n r, ∑ c : Fin m,
        chi ℝ S.1 x *
          ((if symmDiff S.1 T.1 = ψ.hypergraph.edges c then ψ.weights c * signVal (b c) else 0) *
            chi ℝ T.1 x)
      = ∑ c : Fin m, ∑ S : KikuchiVert n r, ∑ T : KikuchiVert n r,
          if symmDiff S.1 T.1 = ψ.hypergraph.edges c then
            ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x
          else 0 := by
        rw [sum_comm]
        conv_lhs =>
          arg 2; ext T
          rw [sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun c _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ ?_
        split_ifs with h
        · rw [← h, ← chi_mul_chi]
          ring
        · ring
    _ = ∑ c : Fin m,
          (evenKikuchiMult n r q : ℝ) *
            (ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) := by
        refine sum_congr rfl fun c _ ↦ ?_
        have hinner : ∀ S : KikuchiVert n r,
            (∑ T : KikuchiVert n r,
              if symmDiff S.1 T.1 = ψ.hypergraph.edges c then
                ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x
              else 0) =
            if #(S.1 ∩ ψ.hypergraph.edges c) = q then
              ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x
            else 0 := by
          intro S
          by_cases hq : #(S.1 ∩ ψ.hypergraph.edges c) = q
          · rw [ite_eq_left hq]
            have hTcard : #(symmDiff S.1 (ψ.hypergraph.edges c)) = r :=
              (card_symmDiff_eq_iff S.2 (ψ.hypergraph.card_eq c)).mpr hq
            let T₀ : KikuchiVert n r := ⟨symmDiff S.1 (ψ.hypergraph.edges c), hTcard⟩
            rw [sum_eq_single T₀]
            · have hsd : symmDiff S.1 T₀.1 = ψ.hypergraph.edges c := by
                simp [T₀, symmDiff_symmDiff_cancel_left]
              rw [ite_eq_left hsd]
            · intro T _ hTne
              have hne : symmDiff S.1 T.1 ≠ ψ.hypergraph.edges c := by
                intro heq
                apply hTne
                apply Subtype.ext
                simp only [T₀]
                rw [← heq, symmDiff_symmDiff_cancel_left]
              rw [ite_eq_right hne]
            · intro hmem
              exact absurd (mem_univ T₀) hmem
          · rw [ite_eq_right hq]
            refine sum_eq_zero fun T _ ↦ ?_
            have hne : symmDiff S.1 T.1 ≠ ψ.hypergraph.edges c := by
              intro heq
              have hT : T.1 = symmDiff S.1 (ψ.hypergraph.edges c) := by
                rw [← heq, symmDiff_symmDiff_cancel_left]
              have hrc : #(symmDiff S.1 (ψ.hypergraph.edges c)) = r := by rw [← hT, T.2]
              exact hq ((card_symmDiff_eq_iff S.2 (ψ.hypergraph.card_eq c)).mp hrc)
            rw [ite_eq_right hne]
        simp_rw [hinner]
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
        rw [card_kikuchiVert_inter_eq hqr (ψ.hypergraph.card_eq c)]

/-- **Spectral-norm value bound (`equ: kikuchi form to xor value even form 2`, `main.tex:508`)**:
`ψ.val b ≤ 2 * ‖B‖_{2 → 2}` whenever `0 < m`, `q ≤ r`, and `r + q ≤ n`. -/
theorem evenKikuchi_val_le_two_mul_opNorm {q n m r : ℕ} (hm : 0 < m) (hqr : q ≤ r)
    (hrn : r + q ≤ n) (ψ : WeightedKXORScheme (2 * q) n m) (b : Fin m → Bool) :
    ψ.val b ≤ 2 * symmOpNorm (evenKikuchiReweighted ψ r b)
      (evenKikuchiReweighted_isHermitian ψ r b) := by
  rw [WeightedKXORScheme.val_le_iff]
  intro x
  have hmult_pos : (0 : ℝ) < (evenKikuchiMult n r q : ℝ) * (m : ℝ) := by
    have h1 : (0 : ℝ) < evenKikuchiMult n r q := by exact_mod_cast evenKikuchiMult_pos hqr hrn
    have h2 : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hq := evenKikuchi_quadForm hm hqr ψ b x
  have hbound := abs_dotProduct_mulVec_le_reweighted
    (evenKikuchiGamma_pos hm hqr hrn ψ.hypergraph)
    (evenKikuchiMatrix_isHermitian ψ r b)
    (x := evenTensorVec x) (y := evenTensorVec x)
    (fun S ↦ by simp [evenTensorVec, abs_chi]) (fun S ↦ by simp [evenTensorVec, abs_chi])
  rw [hq, abs_mul, abs_of_pos hmult_pos, sum_evenKikuchiGamma hqr (by omega) ψ.hypergraph] at hbound
  change (evenKikuchiMult n r q : ℝ) * m * |ψ.eval b x| ≤
    symmOpNorm (evenKikuchiReweighted ψ r b) (evenKikuchiReweighted_isHermitian ψ r b) *
      (2 * m * evenKikuchiMult n r q) at hbound
  nlinarith

/-! ### Exact Walk-Counting Trace Moment Bound (`main.tex:524-549`, `638-642`) -/

/-- Structural recursion helper for `walkPath` on `ℕ`. -/
def walkPathNat {k n m L : ℕ} (H : UniformMultiHypergraph k n m) (S₀ : Finset (Fin n))
    (cs : Fin L → Fin m) : ℕ → Finset (Fin n)
  | 0 => S₀
  | s + 1 =>
    if hs : s < L then symmDiff (walkPathNat H S₀ cs s) (H.edges (cs ⟨s, hs⟩))
    else walkPathNat H S₀ cs s

/-- Follow constraint sequence `cs : Fin L → Fin m` starting from vertex set `S₀`, taking
symmetric difference with `H.edges (cs s)` at each step. -/
def walkPath {k n m L : ℕ} (H : UniformMultiHypergraph k n m) (S₀ : Finset (Fin n))
    (cs : Fin L → Fin m) (s : Fin (L + 1)) : Finset (Fin n) :=
  walkPathNat H S₀ cs s.val

/-- Starting vertex of `walkPath`. -/
@[simp]
theorem walkPath_zero {k n m L : ℕ} (H : UniformMultiHypergraph k n m) (S₀ : Finset (Fin n))
    (cs : Fin L → Fin m) : walkPath H S₀ cs 0 = S₀ := by
  rfl

/-- One-step recurrence of `walkPath`. -/
theorem walkPath_succ {k n m L : ℕ} (H : UniformMultiHypergraph k n m) (S₀ : Finset (Fin n))
    (cs : Fin L → Fin m) (s : Fin L) :
    walkPath H S₀ cs s.succ = symmDiff (walkPath H S₀ cs s.castSucc) (H.edges (cs s)) := by
  simp [walkPath, walkPathNat, s.isLt]

/-- One-step recurrence of `walkPath` at arbitrary `⟨s + 1, hs⟩`. -/
theorem walkPath_mk_succ {k n m L : ℕ} (H : UniformMultiHypergraph k n m) (S₀ : Finset (Fin n))
    (cs : Fin L → Fin m) {s : ℕ} (hs : s + 1 < L + 1) :
    walkPath H S₀ cs ⟨s + 1, hs⟩ =
      symmDiff (walkPath H S₀ cs ⟨s, by omega⟩) (H.edges (cs ⟨s, by omega⟩)) := by
  have hlt : s < L := by omega
  simp [walkPath, walkPathNat, hlt]

/-- Shifting `walkPath` by one step along `Fin.cons c₀ rest`. -/
theorem walkPath_cons_succ {k n m L : ℕ} (H : UniformMultiHypergraph k n m) (S₀ : Finset (Fin n))
    (c₀ : Fin m) (rest : Fin L → Fin m) (s : Fin (L + 1)) :
    walkPath H S₀ (Fin.cons c₀ rest) s.succ =
      walkPath H (symmDiff S₀ (H.edges c₀)) rest s := by
  obtain ⟨s, hs⟩ := s
  induction s with
  | zero =>
    rw [show (⟨0, hs⟩ : Fin (L + 1)).succ = ⟨1, by omega⟩ from rfl, walkPath_mk_succ]
    simp [walkPath, walkPathNat]
  | succ s ih =>
    have hprev := ih (by omega)
    rw [show (⟨s + 1, hs⟩ : Fin (L + 1)).succ = ⟨s + 2, by omega⟩ from rfl]
    conv_lhs => rw [walkPath_mk_succ]
    conv_rhs => rw [walkPath_mk_succ]
    change symmDiff (walkPath H S₀ (Fin.cons c₀ rest) (⟨s, by omega⟩ : Fin (L + 1)).succ)
        (H.edges (Fin.cons (α := fun _ ↦ Fin m) c₀ rest (⟨s, by omega⟩ : Fin L).succ)) =
      symmDiff (walkPath H (symmDiff S₀ (H.edges c₀)) rest ⟨s, by omega⟩)
        (H.edges (rest ⟨s, by omega⟩))
    rw [hprev, Fin.cons_succ]

/-- `cs` defines a valid Kikuchi walk from `S₀` if every step preserves vertex cardinality `r`. -/
def IsValidKikuchiWalk {q n m L : ℕ} (H : UniformMultiHypergraph (2 * q) n m) (_r : ℕ)
    (S₀ : Finset (Fin n)) (cs : Fin L → Fin m) : Prop :=
  ∀ s : Fin L, #(walkPath H S₀ cs s.castSucc ∩ H.edges (cs s)) = q

/-- Decidability of `IsValidKikuchiWalk`. -/
instance instDecidableIsValidKikuchiWalk {q n m L : ℕ} (H : UniformMultiHypergraph (2 * q) n m)
    (r : ℕ) (S₀ : Finset (Fin n)) (cs : Fin L → Fin m) :
    Decidable (IsValidKikuchiWalk H r S₀ cs) :=
  inferInstanceAs (Decidable (∀ s : Fin L, #(walkPath H S₀ cs s.castSucc ∩ H.edges (cs s)) = q))

/-- Every vertex along a valid Kikuchi walk starting at `#S₀ = r` has cardinality `r`. -/
theorem card_walkPath_of_isValid {q n m L : ℕ} {H : UniformMultiHypergraph (2 * q) n m}
    {r : ℕ} {S₀ : Finset (Fin n)} (hS₀ : #S₀ = r) {cs : Fin L → Fin m}
    (hvalid : IsValidKikuchiWalk H r S₀ cs) :
    ∀ s : Fin (L + 1), #(walkPath H S₀ cs s) = r := by
  intro ⟨s, hs⟩
  induction s with
  | zero => exact hS₀
  | succ s ih =>
    have hprev := ih (by omega)
    have hstep := hvalid ⟨s, by omega⟩
    rw [walkPath_mk_succ]
    exact (card_symmDiff_eq_iff hprev (H.card_eq _)).mpr hstep

/-- A closed valid Kikuchi walk returns to `S₀` after `L` steps. -/
def IsValidClosedKikuchiWalk {q n m L : ℕ} (H : UniformMultiHypergraph (2 * q) n m) (r : ℕ)
    (S₀ : Finset (Fin n)) (cs : Fin L → Fin m) : Prop :=
  IsValidKikuchiWalk H r S₀ cs ∧ walkPath H S₀ cs (Fin.last L) = S₀

/-- A closed valid Kikuchi walk returns to its starting vertex `S₀`. -/
theorem IsValidClosedKikuchiWalk.closed {q n m L : ℕ} {H : UniformMultiHypergraph (2 * q) n m}
    {r : ℕ} {S₀ : Finset (Fin n)} {cs : Fin L → Fin m}
    (h : IsValidClosedKikuchiWalk H r S₀ cs) : walkPath H S₀ cs (Fin.last L) = S₀ :=
  h.2

/-- Decidability of `IsValidClosedKikuchiWalk`. -/
instance instDecidableIsValidClosedKikuchiWalk {q n m L : ℕ}
    (H : UniformMultiHypergraph (2 * q) n m) (r : ℕ) (S₀ : Finset (Fin n))
    (cs : Fin L → Fin m) : Decidable (IsValidClosedKikuchiWalk H r S₀ cs) :=
  inferInstanceAs (Decidable (IsValidKikuchiWalk H r S₀ cs ∧ walkPath H S₀ cs (Fin.last L) = S₀))

/-- Product of inverse diagonal weights `γ_S⁻¹` along a Kikuchi walk `(S₀, cs)`. -/
noncomputable def walkGammaWeight {q n m L : ℕ} (H : UniformMultiHypergraph (2 * q) n m)
    (r : ℕ) (S₀ : Finset (Fin n)) (cs : Fin L → Fin m) : ℝ :=
  ∏ s : Fin L,
    if hcard : #(walkPath H S₀ cs s.castSucc) = r then
      (evenKikuchiGamma H r ⟨walkPath H S₀ cs s.castSucc, hcard⟩)⁻¹
    else 0

/-- Nonnegativity of `walkGammaWeight`. -/
theorem walkGammaWeight_nonneg {q n m r L : ℕ} (hm : 0 < m) (hqr : q ≤ r) (hrn : r + q ≤ n)
    (H : UniformMultiHypergraph (2 * q) n m) (S₀ : Finset (Fin n)) (cs : Fin L → Fin m) :
    0 ≤ walkGammaWeight H r S₀ cs := by
  unfold walkGammaWeight
  refine prod_nonneg fun s _ ↦ ?_
  split_ifs with hcard
  · exact inv_nonneg.mpr (evenKikuchiGamma_pos hm hqr hrn H _).le
  · exact le_rfl

/-- Exact expansion of `trace ((Γ⁻¹ A) ^ ℓ)` as a sum over closed valid Kikuchi walks
`(S₀, cs)` (`main.tex:533`). -/
theorem evenKikuchi_trace_eq_sum_walks {q n m r ℓ : ℕ} (hℓ : 0 < ℓ)
    (ψ : WeightedKXORScheme (2 * q) n m) (b : Fin m → Bool) :
    ((diagonal (fun S ↦ (evenKikuchiGamma ψ.hypergraph r S)⁻¹) *
        evenKikuchiMatrix ψ r b) ^ ℓ).trace =
      ∑ S₀ : KikuchiVert n r, ∑ cs : Fin ℓ → Fin m,
        if IsValidClosedKikuchiWalk ψ.hypergraph r S₀.1 cs then
          walkGammaWeight ψ.hypergraph r S₀.1 cs *
            (∏ s : Fin ℓ, ψ.weights (cs s)) * (∏ s : Fin ℓ, signVal (b (cs s)))
        else 0 := by
  classical
  rw [trace_pow_eq_sum_closedWalks _ hℓ]
  have hstep : ∀ (w : Fin ℓ → KikuchiVert n r),
      (∏ s : Fin ℓ,
        (diagonal (fun S ↦ (evenKikuchiGamma ψ.hypergraph r S)⁻¹) *
          evenKikuchiMatrix ψ r b) (w s) (w ⟨(s.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩)) =
      ∑ cs : Fin ℓ → Fin m,
        ∏ s : Fin ℓ,
          if symmDiff (w s).1 (w ⟨(s.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 =
              ψ.hypergraph.edges (cs s) then
            (evenKikuchiGamma ψ.hypergraph r (w s))⁻¹ * (ψ.weights (cs s) * signVal (b (cs s)))
          else 0 := by
    intro w
    simp only [Matrix.diagonal_mul, evenKikuchiMatrix, of_apply, mul_sum, mul_ite, mul_zero]
    rw [Fintype.prod_sum]
  simp_rw [hstep]
  rw [sum_comm]
  have hinner : ∀ (cs : Fin ℓ → Fin m),
      (∑ w : Fin ℓ → KikuchiVert n r,
        ∏ s : Fin ℓ,
          if symmDiff (w s).1 (w ⟨(s.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 =
              ψ.hypergraph.edges (cs s) then
            (evenKikuchiGamma ψ.hypergraph r (w s))⁻¹ * (ψ.weights (cs s) * signVal (b (cs s)))
          else 0) =
      ∑ S₀ : KikuchiVert n r,
        if IsValidClosedKikuchiWalk ψ.hypergraph r S₀.1 cs then
          walkGammaWeight ψ.hypergraph r S₀.1 cs *
            (∏ s : Fin ℓ, ψ.weights (cs s)) * (∏ s : Fin ℓ, signVal (b (cs s)))
        else 0 := by
    intro cs
    -- Group `w : Fin ℓ → KikuchiVert n r` by its starting vertex `w ⟨0, hℓ⟩`
    rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (KikuchiVert n r)))
      (g := fun w : Fin ℓ → KikuchiVert n r ↦ w ⟨0, hℓ⟩) (fun _ _ ↦ mem_univ _)]
    refine sum_congr rfl fun S₀ _ ↦ ?_
    have hmatch : ∀ (w : Fin ℓ → KikuchiVert n r), w ⟨0, hℓ⟩ = S₀ →
        ((∀ s : Fin ℓ,
          symmDiff (w s).1 (w ⟨(s.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 =
            ψ.hypergraph.edges (cs s)) ↔
        (IsValidClosedKikuchiWalk ψ.hypergraph r S₀.1 cs ∧
          ∀ s : Fin ℓ, (w s).1 = walkPath ψ.hypergraph S₀.1 cs s.castSucc)) := by
      intro w hw0
      constructor
      · intro hadj
        have hrec : ∀ (k : ℕ) (hk : k < ℓ),
            (w ⟨k, hk⟩).1 = walkPath ψ.hypergraph S₀.1 cs ⟨k, by omega⟩ := by
          intro k
          induction k with
          | zero =>
            intro hk
            change (w ⟨0, hℓ⟩).1 = S₀.1
            exact congrArg Subtype.val hw0
          | succ k ih =>
            intro hk
            have hk' : k < ℓ := by omega
            have hprev := ih hk'
            have hmod : (k + 1) % ℓ = k + 1 := Nat.mod_eq_of_lt hk
            have hstep' := hadj ⟨k, hk'⟩
            simp only [hmod] at hstep'
            have heq : (w ⟨k + 1, hk⟩).1 =
                symmDiff (w ⟨k, hk'⟩).1 (ψ.hypergraph.edges (cs ⟨k, hk'⟩)) := by
              rw [← hstep', symmDiff_symmDiff_cancel_left]
            rw [heq, hprev, walkPath_mk_succ]
        have hvalid : IsValidKikuchiWalk ψ.hypergraph r S₀.1 cs := by
          intro s
          have hws : (w s).1 = walkPath ψ.hypergraph S₀.1 cs s.castSucc := hrec s.val s.isLt
          have hnext := hadj s
          have hnext_eq : (w ⟨(s.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 =
              symmDiff (w s).1 (ψ.hypergraph.edges (cs s)) := by
            rw [← hnext, symmDiff_symmDiff_cancel_left]
          have hcard : #(symmDiff (w s).1 (ψ.hypergraph.edges (cs s))) = r := by
            rw [← hnext_eq]; exact (w _).2
          rw [← hws]
          exact (card_symmDiff_eq_iff (w s).2 (ψ.hypergraph.card_eq _)).mp hcard
        have hclosed : walkPath ψ.hypergraph S₀.1 cs (Fin.last ℓ) = S₀.1 := by
          have hlast : walkPath ψ.hypergraph S₀.1 cs (Fin.last ℓ) =
              symmDiff (walkPath ψ.hypergraph S₀.1 cs ⟨ℓ - 1, by omega⟩)
                (ψ.hypergraph.edges (cs ⟨ℓ - 1, by omega⟩)) := by
            have h1 : (Fin.last ℓ : Fin (ℓ + 1)) = (⟨ℓ - 1, by omega⟩ : Fin ℓ).succ :=
              Fin.ext (by simp; omega)
            rw [h1, walkPath_succ]
            rfl
          rw [hlast, ← hrec (ℓ - 1) (by omega)]
          have hadj_last := hadj ⟨ℓ - 1, by omega⟩
          have hmod0 : ((ℓ - 1) + 1) % ℓ = 0 := by
            rw [Nat.sub_add_cancel hℓ, Nat.mod_self]
          simp only [hmod0] at hadj_last
          rw [← hadj_last, symmDiff_symmDiff_cancel_left]
          exact congrArg Subtype.val hw0
        exact ⟨⟨hvalid, hclosed⟩, fun s ↦ hrec s.val s.isLt⟩
      · rintro ⟨⟨hvalid, hclosed⟩, hweq⟩ s
        by_cases hlt : s.val + 1 < ℓ
        · have hmod : (s.val + 1) % ℓ = s.val + 1 := Nat.mod_eq_of_lt hlt
          have hs1 : (w ⟨(s.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 =
              symmDiff (w s).1 (ψ.hypergraph.edges (cs s)) := by
            have h1 := hweq ⟨s.val + 1, hlt⟩
            have h2 := hweq s
            have h3 : walkPath ψ.hypergraph S₀.1 cs ⟨s.val + 1, by omega⟩ =
                symmDiff (walkPath ψ.hypergraph S₀.1 cs s.castSucc)
                  (ψ.hypergraph.edges (cs s)) := by
              rw [walkPath_mk_succ]; rfl
            simpa [hmod, h2, h3] using h1
          rw [hs1, symmDiff_symmDiff_cancel_left]
        · have hlast_idx : s.val + 1 = ℓ := by omega
          have hmod : (s.val + 1) % ℓ = 0 := by rw [hlast_idx, Nat.mod_self]
          have hs0 : (w ⟨(s.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 = S₀.1 := by
            have : (⟨(s.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = ⟨0, hℓ⟩ := Fin.ext hmod
            rw [this, hw0]
          have hlast_eq : walkPath ψ.hypergraph S₀.1 cs (Fin.last ℓ) =
              symmDiff (walkPath ψ.hypergraph S₀.1 cs s.castSucc)
                (ψ.hypergraph.edges (cs s)) := by
            have : (Fin.last ℓ : Fin (ℓ + 1)) = s.succ := Fin.ext (by simp; omega)
            rw [this, walkPath_succ]
          calc symmDiff (w s).1 (w ⟨(s.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1
              = symmDiff (walkPath ψ.hypergraph S₀.1 cs s.castSucc) S₀.1 := by rw [hweq s, hs0]
            _ = symmDiff (walkPath ψ.hypergraph S₀.1 cs s.castSucc)
                  (symmDiff (walkPath ψ.hypergraph S₀.1 cs s.castSucc)
                    (ψ.hypergraph.edges (cs s))) := by
                  conv_lhs => arg 2; rw [← hclosed, hlast_eq]
            _ = ψ.hypergraph.edges (cs s) := symmDiff_symmDiff_cancel_left _ _
    by_cases hvc : IsValidClosedKikuchiWalk ψ.hypergraph r S₀.1 cs
    · rw [ite_eq_left hvc]
      let w₀ : Fin ℓ → KikuchiVert n r :=
        fun s ↦ ⟨walkPath ψ.hypergraph S₀.1 cs s.castSucc,
          card_walkPath_of_isValid S₀.2 hvc.1 s.castSucc⟩
      have hw₀_0 : w₀ ⟨0, hℓ⟩ = S₀ := Subtype.ext rfl
      have hw₀_mem : w₀ ∈ univ.filter (fun w : Fin ℓ → KikuchiVert n r ↦ w ⟨0, hℓ⟩ = S₀) :=
        mem_filter.mpr ⟨mem_univ _, hw₀_0⟩
      rw [sum_eq_single w₀]
      · have hadj : ∀ s : Fin ℓ,
            symmDiff (w₀ s).1 (w₀ ⟨(s.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 =
              ψ.hypergraph.edges (cs s) :=
          (hmatch w₀ hw₀_0).mpr ⟨hvc, fun _ ↦ rfl⟩
        have hprod : (∏ s : Fin ℓ,
            if symmDiff (w₀ s).1 (w₀ ⟨(s.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 =
                ψ.hypergraph.edges (cs s) then
              (evenKikuchiGamma ψ.hypergraph r (w₀ s))⁻¹ *
                (ψ.weights (cs s) * signVal (b (cs s)))
            else 0) =
            ∏ s : Fin ℓ,
              (evenKikuchiGamma ψ.hypergraph r (w₀ s))⁻¹ *
                (ψ.weights (cs s) * signVal (b (cs s))) :=
          prod_congr rfl fun s _ ↦ ite_eq_left (hadj s)
        rw [hprod, prod_mul_distrib, prod_mul_distrib, ← mul_assoc]
        congr 2
        unfold walkGammaWeight
        refine prod_congr rfl fun s _ ↦ ?_
        have hcard := card_walkPath_of_isValid S₀.2 hvc.1 s.castSucc
        rw [dite_eq_left hcard]
      · intro w hw hne
        have hw0 := (mem_filter.mp hw).2
        have hnotall : ¬∀ s : Fin ℓ,
            symmDiff (w s).1 (w ⟨(s.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 =
              ψ.hypergraph.edges (cs s) := by
          intro hall
          have hweq := ((hmatch w hw0).mp hall).2
          apply hne
          funext s
          exact Subtype.ext (hweq s)
        push Not at hnotall
        obtain ⟨s₀, hs₀⟩ := hnotall
        exact prod_eq_zero (mem_univ s₀) (ite_eq_right hs₀)
      · intro hnotmem
        exact absurd hw₀_mem hnotmem
    · rw [ite_eq_right hvc]
      refine sum_eq_zero fun w hw ↦ ?_
      have hw0 := (mem_filter.mp hw).2
      have hnotall : ¬∀ s : Fin ℓ,
          symmDiff (w s).1 (w ⟨(s.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 =
            ψ.hypergraph.edges (cs s) := by
        intro hall
        exact hvc ((hmatch w hw0).mp hall).1
      push Not at hnotall
      obtain ⟨s₀, hs₀⟩ := hnotall
      exact prod_eq_zero (mem_univ s₀) (ite_eq_right hs₀)
  simp_rw [hinner]
  exact sum_comm

/-- Total `walkGammaWeight` over all valid length-`L` walks starting at any fixed `S₀` is at
most `1` (used for bounding the `η`-bias perturbation, `main.tex:641`). -/
theorem sum_validWalk_gammaWeight_le_one {q n m r : ℕ} (hm : 0 < m) (hqr : q ≤ r)
    (hrn : r + q ≤ n) (H : UniformMultiHypergraph (2 * q) n m) :
    ∀ (L : ℕ) (S₀ : KikuchiVert n r),
      (∑ cs : Fin L → Fin m,
        if IsValidKikuchiWalk H r S₀.1 cs then walkGammaWeight H r S₀.1 cs else 0) ≤ 1
  | 0, S₀ => by
    calc (∑ cs : Fin 0 → Fin m,
          if IsValidKikuchiWalk H r S₀.1 cs then walkGammaWeight H r S₀.1 cs else 0)
        ≤ ∑ _cs : Fin 0 → Fin m, (1 : ℝ) :=
          sum_le_sum fun cs _ ↦ by split_ifs <;> simp [walkGammaWeight]
      _ = 1 := by simp
  | L + 1, S₀ => by
    classical
    let e : (Fin (L + 1) → Fin m) ≃ Fin m × (Fin L → Fin m) :=
      (Fin.consEquiv (fun _ ↦ Fin m)).symm
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hshift : ∀ (c₀ : Fin m) (rest : Fin L → Fin m) (s : Fin (L + 1)),
        walkPath H S₀.1 (e.symm (c₀, rest)) s.succ =
          walkPath H (symmDiff S₀.1 (H.edges c₀)) rest s :=
      fun c₀ rest s ↦ walkPath_cons_succ H S₀.1 c₀ rest s
    have hterm : ∀ (c₀ : Fin m) (rest : Fin L → Fin m),
        (if IsValidKikuchiWalk H r S₀.1 (e.symm (c₀, rest)) then
          walkGammaWeight H r S₀.1 (e.symm (c₀, rest))
        else 0) =
        if h0 : #(S₀.1 ∩ H.edges c₀) = q then
          (evenKikuchiGamma H r S₀)⁻¹ *
            (if IsValidKikuchiWalk H r (symmDiff S₀.1 (H.edges c₀)) rest then
              walkGammaWeight H r (symmDiff S₀.1 (H.edges c₀)) rest
            else 0)
        else 0 := by
      intro c₀ rest
      have hvalid_iff : IsValidKikuchiWalk H r S₀.1 (e.symm (c₀, rest)) ↔
          #(S₀.1 ∩ H.edges c₀) = q ∧
            IsValidKikuchiWalk H r (symmDiff S₀.1 (H.edges c₀)) rest := by
        constructor
        · intro hv
          refine ⟨by simpa [e] using hv 0, fun s ↦ ?_⟩
          have hs := hv s.succ
          simpa [e, Fin.castSucc_succ, walkPath_cons_succ] using hs
        · rintro ⟨h0, hrest⟩ s
          refine Fin.cases ?_ ?_ s
          · simpa [e] using h0
          · intro s'
            simpa [e, Fin.castSucc_succ, walkPath_cons_succ] using hrest s'
      by_cases h0 : #(S₀.1 ∩ H.edges c₀) = q
      · rw [dite_eq_left h0]
        by_cases hrest : IsValidKikuchiWalk H r (symmDiff S₀.1 (H.edges c₀)) rest
        · have hv : IsValidKikuchiWalk H r S₀.1 (e.symm (c₀, rest)) :=
            hvalid_iff.mpr ⟨h0, hrest⟩
          rw [ite_eq_left hv, ite_eq_left hrest]
          unfold walkGammaWeight
          rw [Fin.prod_univ_succ]
          congr 1
          · change (if hcard : #S₀.1 = r then (evenKikuchiGamma H r ⟨S₀.1, hcard⟩)⁻¹ else 0) = _
            rw [dite_eq_left S₀.2]
          · refine prod_congr rfl fun s _ ↦ ?_
            have hsh := hshift c₀ rest s.castSucc
            simp only [Fin.castSucc_succ, hsh]
        · have hnv : ¬IsValidKikuchiWalk H r S₀.1 (e.symm (c₀, rest)) := by
            intro hv; exact hrest (hvalid_iff.mp hv).2
          rw [ite_eq_right hnv, ite_eq_right hrest, mul_zero]
      · have hnv : ¬IsValidKikuchiWalk H r S₀.1 (e.symm (c₀, rest)) := by
          intro hv; exact h0 (hvalid_iff.mp hv).1
        rw [ite_eq_right hnv, dite_eq_right h0]
    simp_rw [hterm]
    have hinner : ∀ c₀ : Fin m,
        (∑ rest : Fin L → Fin m,
          if h0 : #(S₀.1 ∩ H.edges c₀) = q then
            (evenKikuchiGamma H r S₀)⁻¹ *
              (if IsValidKikuchiWalk H r (symmDiff S₀.1 (H.edges c₀)) rest then
                walkGammaWeight H r (symmDiff S₀.1 (H.edges c₀)) rest
              else 0)
          else 0) ≤
        if #(S₀.1 ∩ H.edges c₀) = q then (evenKikuchiGamma H r S₀)⁻¹ else 0 := by
      intro c₀
      by_cases h0 : #(S₀.1 ∩ H.edges c₀) = q
      · simp only [h0, ↓reduceDIte, ↓reduceIte, ← mul_sum]
        have hS₁ : #(symmDiff S₀.1 (H.edges c₀)) = r :=
          (card_symmDiff_eq_iff S₀.2 (H.card_eq c₀)).mpr h0
        have ih := sum_validWalk_gammaWeight_le_one hm hqr hrn H L ⟨_, hS₁⟩
        have hinv : 0 ≤ (evenKikuchiGamma H r S₀)⁻¹ :=
          inv_nonneg.mpr (evenKikuchiGamma_pos hm hqr hrn H S₀).le
        nlinarith
      · simp [h0]
    calc ∑ c₀ : Fin m, ∑ rest : Fin L → Fin m, _
        ≤ ∑ c₀ : Fin m, if #(S₀.1 ∩ H.edges c₀) = q then (evenKikuchiGamma H r S₀)⁻¹ else 0 :=
          sum_le_sum fun c₀ _ ↦ hinner c₀
      _ = (evenKikuchiDeg H r S₀ : ℝ) * (evenKikuchiGamma H r S₀)⁻¹ := by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
          rfl
      _ ≤ 1 := by
          have hpos := evenKikuchiGamma_pos hm hqr hrn H S₀
          have hd_pos := evenKikuchiAvgDeg_pos hm hqr hrn
          rw [← div_eq_mul_inv, div_le_one hpos]
          unfold evenKikuchiGamma
          linarith

/-- Predicate that a valid length-`L` walk `cs` only introduces new constraints at steps in `F`,
with all steps `s ∉ F` choosing from `seen ∪ {cs r | r < s}`. -/
def IsGuidedKikuchiWalk {q n m L : ℕ} (H : UniformMultiHypergraph (2 * q) n m) (r : ℕ)
    (S₀ : Finset (Fin n)) (seen : Finset (Fin m)) (F : Finset (Fin L))
    (cs : Fin L → Fin m) : Prop :=
  IsValidKikuchiWalk H r S₀ cs ∧
    ∀ s : Fin L, s ∉ F → cs s ∈ seen ∨ ∃ t : Fin L, t < s ∧ cs t = cs s

/-- Decidability of `IsGuidedKikuchiWalk`. -/
instance instDecidableIsGuidedKikuchiWalk {q n m L : ℕ} (H : UniformMultiHypergraph (2 * q) n m)
    (r : ℕ) (S₀ : Finset (Fin n)) (seen : Finset (Fin m)) (F : Finset (Fin L))
    (cs : Fin L → Fin m) : Decidable (IsGuidedKikuchiWalk H r S₀ seen F cs) :=
  inferInstanceAs (Decidable (IsValidKikuchiWalk H r S₀ cs ∧
    ∀ s : Fin L, s ∉ F → cs s ∈ seen ∨ ∃ t : Fin L, t < s ∧ cs t = cs s))

/-- Guided walk weight bound: for a fixed first-occurrence schedule `F : Finset (Fin L)` with
`#seen + #F ≤ p`, the total `walkGammaWeight` of all guided walks from `S₀` is at most
`(p / d) ^ (L - #F)` (`main.tex:542`, exact multi-edge correction). -/
theorem sum_guidedWalk_gammaWeight_le {q n m r p : ℕ} (hm : 0 < m) (hqr : q ≤ r)
    (hrn : r + q ≤ n) (H : UniformMultiHypergraph (2 * q) n m) :
    ∀ (L : ℕ) (S₀ : KikuchiVert n r) (seen : Finset (Fin m)) (F : Finset (Fin L)),
      #seen + #F ≤ p →
      (∑ cs : Fin L → Fin m,
        if IsGuidedKikuchiWalk H r S₀.1 seen F cs then walkGammaWeight H r S₀.1 cs else 0) ≤
        ((p : ℝ) / evenKikuchiAvgDeg n m r q) ^ (L - #F)
  | 0, S₀, seen, F, _ => by
    have hF0 : #F = 0 := by
      have hle := card_le_univ F
      simpa using hle
    rw [hF0, Nat.sub_zero, pow_zero]
    calc (∑ cs : Fin 0 → Fin m,
          if IsGuidedKikuchiWalk H r S₀.1 seen F cs then walkGammaWeight H r S₀.1 cs else 0)
        ≤ ∑ _cs : Fin 0 → Fin m, (1 : ℝ) :=
          sum_le_sum fun cs _ ↦ by split_ifs <;> simp [walkGammaWeight]
      _ = 1 := by simp
  | L + 1, S₀, seen, F, hp => by
    classical
    let d := evenKikuchiAvgDeg n m r q
    have hd_pos : 0 < d := evenKikuchiAvgDeg_pos hm hqr hrn
    let e : (Fin (L + 1) → Fin m) ≃ Fin m × (Fin L → Fin m) :=
      (Fin.consEquiv (fun _ ↦ Fin m)).symm
    let F' : Finset (Fin L) := univ.filter (fun s : Fin L ↦ s.succ ∈ F)
    have hFcard : #F = #F' + (if (0 : Fin (L + 1)) ∈ F then 1 else 0) := by
      have hsplit : F = (F'.image Fin.succ) ∪ (if (0 : Fin (L + 1)) ∈ F then {0} else ∅) := by
        ext x
        refine Fin.cases ?_ ?_ x
        · by_cases h0 : (0 : Fin (L + 1)) ∈ F <;> simp [h0]
        · intro s
          by_cases h0 : (0 : Fin (L + 1)) ∈ F <;> simp [h0, F', Fin.succ_ne_zero]
      have hdisj : Disjoint (F'.image Fin.succ) (if (0 : Fin (L + 1)) ∈ F then {0} else ∅) := by
        rw [disjoint_left]
        intro x hx1 hx2
        obtain ⟨s, _, rfl⟩ := mem_image.mp hx1
        by_cases h0 : (0 : Fin (L + 1)) ∈ F
        · rw [ite_eq_left h0, mem_singleton] at hx2
          exact Fin.succ_ne_zero s hx2
        · rw [ite_eq_right h0] at hx2
          exact notMem_empty _ hx2
      rw [hsplit, card_union_of_disjoint hdisj, card_image_of_injective _ (Fin.succ_injective _)]
      by_cases h0 : (0 : Fin (L + 1)) ∈ F <;> simp [h0]
    have hF'le : #F' ≤ L := (card_le_univ F').trans_eq (by simp)
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hshift : ∀ (c₀ : Fin m) (rest : Fin L → Fin m) (s : Fin (L + 1)),
        walkPath H S₀.1 (e.symm (c₀, rest)) s.succ =
          walkPath H (symmDiff S₀.1 (H.edges c₀)) rest s :=
      fun c₀ rest s ↦ walkPath_cons_succ H S₀.1 c₀ rest s
    have hguided_iff : ∀ (c₀ : Fin m) (rest : Fin L → Fin m),
        IsGuidedKikuchiWalk H r S₀.1 seen F (e.symm (c₀, rest)) ↔
          #(S₀.1 ∩ H.edges c₀) = q ∧ ((0 : Fin (L + 1)) ∉ F → c₀ ∈ seen) ∧
            IsGuidedKikuchiWalk H r (symmDiff S₀.1 (H.edges c₀)) (insert c₀ seen) F' rest := by
      intro c₀ rest
      constructor
      · rintro ⟨hv, hg⟩
        have h0 : #(S₀.1 ∩ H.edges c₀) = q := by simpa [e] using hv 0
        have hc0 : (0 : Fin (L + 1)) ∉ F → c₀ ∈ seen := by
          intro h0F
          rcases hg 0 h0F with hmem | ⟨t, ht, _⟩
          · simpa [e] using hmem
          · exact absurd ht (Fin.not_lt_zero t)
        refine ⟨h0, hc0, fun s ↦ ?_, fun s hsF' ↦ ?_⟩
        · simpa [e, Fin.castSucc_succ, walkPath_cons_succ] using hv s.succ
        · have hsF : s.succ ∉ F := by simpa [F'] using hsF'
          rcases hg s.succ hsF with hmem | ⟨t, ht, heq⟩
          · exact Or.inl (mem_insert_of_mem hmem)
          · refine Fin.cases ?_ ?_ t ht heq
            · intro _ heq0
              exact Or.inl (mem_insert.mpr (Or.inl (by simpa [e] using heq0.symm)))
            · intro t' ht' heq'
              exact Or.inr ⟨t', Fin.succ_lt_succ_iff.mp ht', by simpa [e] using heq'⟩
      · rintro ⟨h0, hc0, hvrest, hgrest⟩
        refine ⟨fun s ↦ ?_, fun s hsF ↦ ?_⟩
        · refine Fin.cases ?_ ?_ s
          · simpa [e] using h0
          · intro s'
            simpa [e, Fin.castSucc_succ, walkPath_cons_succ] using hvrest s'
        · refine Fin.cases ?_ ?_ s hsF
          · intro h0F
            exact Or.inl (by simpa [e] using hc0 h0F)
          · intro s' hs'F
            have hs'F' : s' ∉ F' := by simpa [F'] using hs'F
            rcases hgrest s' hs'F' with hmem | ⟨t', ht', heq'⟩
            · rcases mem_insert.mp hmem with heq | hseen
              · exact Or.inr ⟨0, Fin.succ_pos s', by simpa [e] using heq.symm⟩
              · exact Or.inl (by simpa [e] using hseen)
            · exact Or.inr ⟨t'.succ, Fin.succ_lt_succ_iff.mpr ht', by simpa [e] using heq'⟩
    have hsplit_term : ∀ (c₀ : Fin m) (rest : Fin L → Fin m),
        (if IsGuidedKikuchiWalk H r S₀.1 seen F (e.symm (c₀, rest)) then
          walkGammaWeight H r S₀.1 (e.symm (c₀, rest))
        else 0) =
        if h0 : #(S₀.1 ∩ H.edges c₀) = q ∧ ((0 : Fin (L + 1)) ∉ F → c₀ ∈ seen) then
          (evenKikuchiGamma H r S₀)⁻¹ *
            (if IsGuidedKikuchiWalk H r (symmDiff S₀.1 (H.edges c₀)) (insert c₀ seen) F' rest then
              walkGammaWeight H r (symmDiff S₀.1 (H.edges c₀)) rest
            else 0)
        else 0 := by
      intro c₀ rest
      by_cases h0 : #(S₀.1 ∩ H.edges c₀) = q ∧ ((0 : Fin (L + 1)) ∉ F → c₀ ∈ seen)
      · rw [dite_eq_left h0]
        by_cases hrest :
            IsGuidedKikuchiWalk H r (symmDiff S₀.1 (H.edges c₀)) (insert c₀ seen) F' rest
        · have hg : IsGuidedKikuchiWalk H r S₀.1 seen F (e.symm (c₀, rest)) :=
            (hguided_iff c₀ rest).mpr ⟨h0.1, h0.2, hrest⟩
          rw [ite_eq_left hg, ite_eq_left hrest]
          unfold walkGammaWeight
          rw [Fin.prod_univ_succ]
          congr 1
          · change (if hcard : #S₀.1 = r then (evenKikuchiGamma H r ⟨S₀.1, hcard⟩)⁻¹ else 0) = _
            rw [dite_eq_left S₀.2]
          · refine prod_congr rfl fun s _ ↦ ?_
            have hsh := hshift c₀ rest s.castSucc
            simp only [Fin.castSucc_succ, hsh]
        · have hng : ¬IsGuidedKikuchiWalk H r S₀.1 seen F (e.symm (c₀, rest)) := by
            intro hg; exact hrest ((hguided_iff c₀ rest).mp hg).2.2
          rw [ite_eq_right hng, ite_eq_right hrest, mul_zero]
      · have hng : ¬IsGuidedKikuchiWalk H r S₀.1 seen F (e.symm (c₀, rest)) := by
          intro hg
          have h' := (hguided_iff c₀ rest).mp hg
          exact h0 ⟨h'.1, h'.2.1⟩
        rw [ite_eq_right hng, dite_eq_right h0]
    simp_rw [hsplit_term]
    by_cases h0F : (0 : Fin (L + 1)) ∈ F
    · have hcardEq : #F = #F' + 1 := by simpa [h0F] using hFcard
      have hexp : L + 1 - #F = L - #F' := by omega
      rw [hexp]
      have hinner : ∀ c₀ : Fin m,
          (∑ rest : Fin L → Fin m,
            if h0 : #(S₀.1 ∩ H.edges c₀) = q ∧ ((0 : Fin (L + 1)) ∉ F → c₀ ∈ seen) then
              (evenKikuchiGamma H r S₀)⁻¹ *
                (if IsGuidedKikuchiWalk H r (symmDiff S₀.1 (H.edges c₀)) (insert c₀ seen) F' rest
                then walkGammaWeight H r (symmDiff S₀.1 (H.edges c₀)) rest else 0)
            else 0) ≤
          if #(S₀.1 ∩ H.edges c₀) = q then
            (evenKikuchiGamma H r S₀)⁻¹ * ((p : ℝ) / d) ^ (L - #F')
          else 0 := by
        intro c₀
        by_cases hq' : #(S₀.1 ∩ H.edges c₀) = q
        · have hcond : #(S₀.1 ∩ H.edges c₀) = q ∧ ((0 : Fin (L + 1)) ∉ F → c₀ ∈ seen) :=
            ⟨hq', fun hnot ↦ absurd h0F hnot⟩
          rw [ite_eq_left hq']
          simp_rw [dite_eq_left hcond]
          rw [← mul_sum]
          have hS₁ : #(symmDiff S₀.1 (H.edges c₀)) = r :=
            (card_symmDiff_eq_iff S₀.2 (H.card_eq c₀)).mpr hq'
          have hseen_le : #(insert c₀ seen) + #F' ≤ p := by
            have := card_insert_le c₀ seen
            omega
          have ih := sum_guidedWalk_gammaWeight_le hm hqr hrn H L ⟨_, hS₁⟩
            (insert c₀ seen) F' hseen_le
          exact mul_le_mul_of_nonneg_left ih
            (inv_nonneg.mpr (evenKikuchiGamma_pos hm hqr hrn H S₀).le)
        · have hnc : ¬(#(S₀.1 ∩ H.edges c₀) = q ∧ ((0 : Fin (L + 1)) ∉ F → c₀ ∈ seen)) :=
            fun h ↦ hq' h.1
          rw [ite_eq_right hq']
          simp_rw [dite_eq_right hnc, sum_const_zero]
          exact le_rfl
      calc ∑ c₀ : Fin m, ∑ rest : Fin L → Fin m, _
          ≤ ∑ c₀ : Fin m,
              if #(S₀.1 ∩ H.edges c₀) = q then
                (evenKikuchiGamma H r S₀)⁻¹ * ((p : ℝ) / d) ^ (L - #F')
              else 0 := sum_le_sum fun c₀ _ ↦ hinner c₀
        _ = ((evenKikuchiDeg H r S₀ : ℝ) * (evenKikuchiGamma H r S₀)⁻¹) *
              ((p : ℝ) / d) ^ (L - #F') := by
            rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_assoc]
            rfl
        _ ≤ 1 * ((p : ℝ) / d) ^ (L - #F') := by
            gcongr
            have hpos := evenKikuchiGamma_pos hm hqr hrn H S₀
            rw [← div_eq_mul_inv, div_le_one hpos]
            unfold evenKikuchiGamma
            linarith
        _ = ((p : ℝ) / d) ^ (L - #F') := one_mul _
    · have hcardEq : #F = #F' := by simpa [h0F] using hFcard
      have hexp : L + 1 - #F = (L - #F') + 1 := by omega
      rw [hexp, pow_succ']
      have hinner : ∀ c₀ : Fin m,
          (∑ rest : Fin L → Fin m,
            if h0 : #(S₀.1 ∩ H.edges c₀) = q ∧ ((0 : Fin (L + 1)) ∉ F → c₀ ∈ seen) then
              (evenKikuchiGamma H r S₀)⁻¹ *
                (if IsGuidedKikuchiWalk H r (symmDiff S₀.1 (H.edges c₀)) (insert c₀ seen) F' rest
                then walkGammaWeight H r (symmDiff S₀.1 (H.edges c₀)) rest else 0)
            else 0) ≤
          if c₀ ∈ seen then
            d⁻¹ * ((p : ℝ) / d) ^ (L - #F')
          else 0 := by
        intro c₀
        by_cases hc : c₀ ∈ seen
        · rw [ite_eq_left hc]
          by_cases hq' : #(S₀.1 ∩ H.edges c₀) = q
          · have hcond : #(S₀.1 ∩ H.edges c₀) = q ∧ ((0 : Fin (L + 1)) ∉ F → c₀ ∈ seen) :=
              ⟨hq', fun _ ↦ hc⟩
            simp_rw [dite_eq_left hcond]
            rw [← mul_sum]
            have hS₁ : #(symmDiff S₀.1 (H.edges c₀)) = r :=
              (card_symmDiff_eq_iff S₀.2 (H.card_eq c₀)).mpr hq'
            have hins : insert c₀ seen = seen := insert_eq_of_mem hc
            have hseen_le : #(insert c₀ seen) + #F' ≤ p := by rw [hins]; omega
            have ih := sum_guidedWalk_gammaWeight_le hm hqr hrn H L ⟨_, hS₁⟩
              (insert c₀ seen) F' hseen_le
            have hinv_le : (evenKikuchiGamma H r S₀)⁻¹ ≤ d⁻¹ := by
              apply inv_anti₀ hd_pos
              unfold evenKikuchiGamma
              have : (0 : ℝ) ≤ evenKikuchiDeg H r S₀ := Nat.cast_nonneg _
              linarith
            calc (evenKikuchiGamma H r S₀)⁻¹ * _
                ≤ (evenKikuchiGamma H r S₀)⁻¹ * ((p : ℝ) / d) ^ (L - #F') :=
                  mul_le_mul_of_nonneg_left ih
                    (inv_nonneg.mpr (evenKikuchiGamma_pos hm hqr hrn H S₀).le)
              _ ≤ d⁻¹ * ((p : ℝ) / d) ^ (L - #F') :=
                  mul_le_mul_of_nonneg_right hinv_le (by positivity)
          · have hnc : ¬(#(S₀.1 ∩ H.edges c₀) = q ∧ ((0 : Fin (L + 1)) ∉ F → c₀ ∈ seen)) :=
              fun h ↦ hq' h.1
            simp_rw [dite_eq_right hnc, sum_const_zero]
            positivity
        · have hnc : ¬(#(S₀.1 ∩ H.edges c₀) = q ∧ ((0 : Fin (L + 1)) ∉ F → c₀ ∈ seen)) :=
            fun h ↦ hc (h.2 h0F)
          rw [ite_eq_right hc]
          simp_rw [dite_eq_right hnc, sum_const_zero]
          exact le_rfl
      calc ∑ c₀ : Fin m, ∑ rest : Fin L → Fin m, _
          ≤ ∑ c₀ : Fin m, if c₀ ∈ seen then d⁻¹ * ((p : ℝ) / d) ^ (L - #F') else 0 :=
            sum_le_sum fun c₀ _ ↦ hinner c₀
        _ = (#seen : ℝ) * (d⁻¹ * ((p : ℝ) / d) ^ (L - #F')) := by
            rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
        _ ≤ (p : ℝ) * (d⁻¹ * ((p : ℝ) / d) ^ (L - #F')) := by
            have hsp : (#seen : ℝ) ≤ p := by exact_mod_cast (show #seen ≤ p by omega)
            gcongr
        _ = (p : ℝ) / d * ((p : ℝ) / d) ^ (L - #F') := by rw [div_eq_mul_inv, mul_assoc]

/-- **Core Even-Arity Trace Moment Bound (`main.tex:542`, `641`)**:
For any weighted `(2q)`-XOR scheme `ψ`, Kikuchi level `r` (`q ≤ r`, `r + q ≤ n`), positive
integer `p`, and `(2p)`-wise `η`-biased distribution `D` (`0 ≤ η`), provided `p ≤ d` where
`d = evenKikuchiAvgDeg n m r q`:
`E_{b ~ D}[trace (B_b ^ (2p))] ≤ binom(n, r) * (4 p / d) ^ p + η * binom(n, r)`. -/
theorem evenKikuchi_expect_trace_pow_le {q n m r p : ℕ} (hm : 0 < m) (hqr : q ≤ r)
    (hrn : r + q ≤ n) (hp : 0 < p) {η : ℝ} (hη : 0 ≤ η) {D : PMF (Fin m → Bool)}
    (hD : IsKWiseSmallBias (2 * p) η D) (ψ : WeightedKXORScheme (2 * q) n m)
    (hpd : (p : ℝ) ≤ evenKikuchiAvgDeg n m r q) :
    (∑ b : Fin m → Bool, (D b).toReal * ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace) ≤
      (n.choose r : ℝ) * (4 * (p : ℝ) / evenKikuchiAvgDeg n m r q) ^ p +
        η * (n.choose r : ℝ) := by
  classical
  let d := evenKikuchiAvgDeg n m r q
  have hd_pos : 0 < d := evenKikuchiAvgDeg_pos hm hqr hrn
  have hℓ : 0 < 2 * p := by omega
  have htrace_eq : ∀ b : Fin m → Bool,
      ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace =
        ∑ S₀ : KikuchiVert n r, ∑ cs : Fin (2 * p) → Fin m,
          if IsValidClosedKikuchiWalk ψ.hypergraph r S₀.1 cs then
            walkGammaWeight ψ.hypergraph r S₀.1 cs *
              (∏ s : Fin (2 * p), ψ.weights (cs s)) * (∏ s : Fin (2 * p), signVal (b (cs s)))
          else 0 := by
    intro b
    unfold evenKikuchiReweighted
    rw [trace_reweightMatrix_pow (evenKikuchiGamma_pos hm hqr hrn ψ.hypergraph)]
    exact evenKikuchi_trace_eq_sum_walks hℓ ψ b
  simp_rw [htrace_eq]
  -- Swap expectation with walk sums
  have hswap :
      (∑ b : Fin m → Bool, (D b).toReal *
        ∑ S₀ : KikuchiVert n r, ∑ cs : Fin (2 * p) → Fin m,
          if IsValidClosedKikuchiWalk ψ.hypergraph r S₀.1 cs then
            walkGammaWeight ψ.hypergraph r S₀.1 cs *
              (∏ s : Fin (2 * p), ψ.weights (cs s)) * (∏ s : Fin (2 * p), signVal (b (cs s)))
          else 0) =
      ∑ S₀ : KikuchiVert n r, ∑ cs : Fin (2 * p) → Fin m,
        if IsValidClosedKikuchiWalk ψ.hypergraph r S₀.1 cs then
          walkGammaWeight ψ.hypergraph r S₀.1 cs * (∏ s : Fin (2 * p), ψ.weights (cs s)) *
            (∑ b : Fin m → Bool, (D b).toReal * ∏ s : Fin (2 * p), signVal (b (cs s)))
        else 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun S₀ _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun cs _ ↦ ?_
    by_cases hvc : IsValidClosedKikuchiWalk ψ.hypergraph r S₀.1 cs
    · simp only [hvc, ↓reduceIte]
      refine sum_congr rfl fun b _ ↦ by ring
    · simp [hvc]
  rw [hswap]
  -- Split into even-multiplicity walks (`oddSupport cs = ∅`) and non-even walks
  have hterm_le : ∀ (S₀ : KikuchiVert n r) (cs : Fin (2 * p) → Fin m),
      (if IsValidClosedKikuchiWalk ψ.hypergraph r S₀.1 cs then
        walkGammaWeight ψ.hypergraph r S₀.1 cs * (∏ s : Fin (2 * p), ψ.weights (cs s)) *
          (∑ b : Fin m → Bool, (D b).toReal * ∏ s : Fin (2 * p), signVal (b (cs s)))
      else 0) ≤
      (if IsValidKikuchiWalk ψ.hypergraph r S₀.1 cs ∧ oddSupport cs = ∅ then
        walkGammaWeight ψ.hypergraph r S₀.1 cs
      else 0) +
      η * (if IsValidKikuchiWalk ψ.hypergraph r S₀.1 cs then
        walkGammaWeight ψ.hypergraph r S₀.1 cs
      else 0) := by
    intro S₀ cs
    have hgw : 0 ≤ walkGammaWeight ψ.hypergraph r S₀.1 cs :=
      walkGammaWeight_nonneg hm hqr hrn ψ.hypergraph S₀.1 cs
    have hw_le : |∏ s : Fin (2 * p), ψ.weights (cs s)| ≤ 1 := by
      rw [abs_prod]
      have hprod1 : ∀ (T : Finset (Fin (2 * p))), (∏ s ∈ T, |ψ.weights (cs s)|) ≤ 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [prod_insert ha]
          have h1 := ψ.abs_weight_le_one (cs a)
          have h2 : 0 ≤ |ψ.weights (cs a)| := abs_nonneg _
          have h3 : 0 ≤ ∏ x ∈ s, |ψ.weights (cs x)| := prod_nonneg fun _ _ ↦ abs_nonneg _
          nlinarith
      exact hprod1 univ
    by_cases hvc : IsValidClosedKikuchiWalk ψ.hypergraph r S₀.1 cs
    · rw [ite_eq_left hvc, ite_eq_left hvc.1]
      by_cases hodd : oddSupport cs = ∅
      · rw [ite_eq_left ⟨hvc.1, hodd⟩]
        have hsign : ∀ b : Fin m → Bool, (∏ s : Fin (2 * p), signVal (b (cs s))) = 1 := by
          intro b
          rw [prod_signVal_eq_chi_oddSupport, hodd, chi_empty]
        simp_rw [hsign, mul_one, sum_toReal, mul_one]
        have hle1 : walkGammaWeight ψ.hypergraph r S₀.1 cs *
            (∏ s : Fin (2 * p), ψ.weights (cs s)) ≤ walkGammaWeight ψ.hypergraph r S₀.1 cs := by
          calc _ ≤ walkGammaWeight ψ.hypergraph r S₀.1 cs *
                |∏ s : Fin (2 * p), ψ.weights (cs s)| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hgw
            _ ≤ walkGammaWeight ψ.hypergraph r S₀.1 cs * 1 :=
                mul_le_mul_of_nonneg_left hw_le hgw
            _ = walkGammaWeight ψ.hypergraph r S₀.1 cs := mul_one _
        nlinarith [mul_nonneg hη hgw]
      · rw [ite_eq_right (fun h : IsValidKikuchiWalk ψ.hypergraph r S₀.1 cs ∧ oddSupport cs = ∅ ↦
          hodd h.2), zero_add]
        have hne : (oddSupport cs).Nonempty := nonempty_iff_ne_empty.mpr hodd
        have hbias := abs_expect_prod_signVal_le_of_isKWiseSmallBias hD cs hne
        calc walkGammaWeight ψ.hypergraph r S₀.1 cs * (∏ s : Fin (2 * p), ψ.weights (cs s)) *
              (∑ b : Fin m → Bool, (D b).toReal * ∏ s : Fin (2 * p), signVal (b (cs s)))
            ≤ |walkGammaWeight ψ.hypergraph r S₀.1 cs * (∏ s : Fin (2 * p), ψ.weights (cs s)) *
                (∑ b : Fin m → Bool, (D b).toReal * ∏ s : Fin (2 * p), signVal (b (cs s)))| :=
              le_abs_self _
          _ = walkGammaWeight ψ.hypergraph r S₀.1 cs * |∏ s : Fin (2 * p), ψ.weights (cs s)| *
                |∑ b : Fin m → Bool, (D b).toReal * ∏ s : Fin (2 * p), signVal (b (cs s))| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hgw]
          _ ≤ walkGammaWeight ψ.hypergraph r S₀.1 cs * 1 * η := by
              have h1 : walkGammaWeight ψ.hypergraph r S₀.1 cs *
                  |∏ s : Fin (2 * p), ψ.weights (cs s)| ≤
                  walkGammaWeight ψ.hypergraph r S₀.1 cs * 1 :=
                mul_le_mul_of_nonneg_left hw_le hgw
              have h2 : 0 ≤ walkGammaWeight ψ.hypergraph r S₀.1 cs *
                  |∏ s : Fin (2 * p), ψ.weights (cs s)| := by positivity
              nlinarith
          _ = η * walkGammaWeight ψ.hypergraph r S₀.1 cs := by ring
    · rw [ite_eq_right hvc]
      apply add_nonneg
      · split_ifs <;> linarith
      · apply mul_nonneg hη
        split_ifs <;> linarith
  -- Bound each starting vertex `S₀`
  have hperS : ∀ S₀ : KikuchiVert n r,
      (∑ cs : Fin (2 * p) → Fin m,
        if IsValidClosedKikuchiWalk ψ.hypergraph r S₀.1 cs then
          walkGammaWeight ψ.hypergraph r S₀.1 cs * (∏ s : Fin (2 * p), ψ.weights (cs s)) *
            (∑ b : Fin m → Bool, (D b).toReal * ∏ s : Fin (2 * p), signVal (b (cs s)))
        else 0) ≤
      (4 * (p : ℝ) / d) ^ p + η := by
    intro S₀
    have h1 : (∑ cs : Fin (2 * p) → Fin m,
        if IsValidClosedKikuchiWalk ψ.hypergraph r S₀.1 cs then
          walkGammaWeight ψ.hypergraph r S₀.1 cs * (∏ s : Fin (2 * p), ψ.weights (cs s)) *
            (∑ b : Fin m → Bool, (D b).toReal * ∏ s : Fin (2 * p), signVal (b (cs s)))
        else 0) ≤
        (∑ cs : Fin (2 * p) → Fin m,
          if IsValidKikuchiWalk ψ.hypergraph r S₀.1 cs ∧ oddSupport cs = ∅ then
            walkGammaWeight ψ.hypergraph r S₀.1 cs
          else 0) +
        η * (∑ cs : Fin (2 * p) → Fin m,
          if IsValidKikuchiWalk ψ.hypergraph r S₀.1 cs then
            walkGammaWeight ψ.hypergraph r S₀.1 cs
          else 0) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun cs _ ↦ hterm_le S₀ cs
    have hpart2 : (∑ cs : Fin (2 * p) → Fin m,
        if IsValidKikuchiWalk ψ.hypergraph r S₀.1 cs then
          walkGammaWeight ψ.hypergraph r S₀.1 cs
        else 0) ≤ 1 :=
      sum_validWalk_gammaWeight_le_one hm hqr hrn ψ.hypergraph (2 * p) S₀
    -- Cover even-multiplicity walks by all `F : Finset (Fin (2*p))` with `#F ≤ p`
    have hcover : ∀ cs : Fin (2 * p) → Fin m,
        (if IsValidKikuchiWalk ψ.hypergraph r S₀.1 cs ∧ oddSupport cs = ∅ then
          walkGammaWeight ψ.hypergraph r S₀.1 cs
        else 0) ≤
        ∑ F : Finset (Fin (2 * p)) with #F ≤ p,
          if IsGuidedKikuchiWalk ψ.hypergraph r S₀.1 ∅ F cs then
            walkGammaWeight ψ.hypergraph r S₀.1 cs
          else 0 := by
      intro cs
      have hgw := walkGammaWeight_nonneg hm hqr hrn ψ.hypergraph S₀.1 cs
      by_cases hcond : IsValidKikuchiWalk ψ.hypergraph r S₀.1 cs ∧ oddSupport cs = ∅
      · rw [ite_eq_left hcond]
        let F₀ : Finset (Fin (2 * p)) :=
          univ.filter (fun s : Fin (2 * p) ↦ ∀ t : Fin (2 * p), t < s → cs t ≠ cs s)
        have hF₀_card : #F₀ ≤ p := by
          have := card_firstOccurrences_le_div_two hcond.2
          simpa [F₀] using this
        have hF₀_guided : IsGuidedKikuchiWalk ψ.hypergraph r S₀.1 ∅ F₀ cs := by
          refine ⟨hcond.1, fun s hs ↦ ?_⟩
          have hnot : ¬∀ t : Fin (2 * p), t < s → cs t ≠ cs s := by
            intro hall
            exact hs (mem_filter.mpr ⟨mem_univ s, hall⟩)
          push Not at hnot
          exact Or.inr hnot
        calc walkGammaWeight ψ.hypergraph r S₀.1 cs
            = if IsGuidedKikuchiWalk ψ.hypergraph r S₀.1 ∅ F₀ cs then
                walkGammaWeight ψ.hypergraph r S₀.1 cs else 0 := (ite_eq_left hF₀_guided).symm
          _ ≤ ∑ F : Finset (Fin (2 * p)) with #F ≤ p,
                if IsGuidedKikuchiWalk ψ.hypergraph r S₀.1 ∅ F cs then
                  walkGammaWeight ψ.hypergraph r S₀.1 cs else 0 := by
              refine single_le_sum
                (s := univ.filter fun F : Finset (Fin (2 * p)) ↦ #F ≤ p)
                (f := fun F ↦ if IsGuidedKikuchiWalk ψ.hypergraph r S₀.1 ∅ F cs then
                  walkGammaWeight ψ.hypergraph r S₀.1 cs else 0)
                (fun F _ ↦ ?_) (mem_filter.mpr ⟨mem_univ F₀, hF₀_card⟩)
              split_ifs <;> linarith
      · rw [ite_eq_right hcond]
        refine sum_nonneg fun F _ ↦ ?_
        split_ifs <;> linarith
    have hpd1 : (p : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr hpd
    have hpart1 : (∑ cs : Fin (2 * p) → Fin m,
        if IsValidKikuchiWalk ψ.hypergraph r S₀.1 cs ∧ oddSupport cs = ∅ then
          walkGammaWeight ψ.hypergraph r S₀.1 cs
        else 0) ≤ (4 * (p : ℝ) / d) ^ p := by
      calc (∑ cs : Fin (2 * p) → Fin m, _)
          ≤ ∑ cs : Fin (2 * p) → Fin m, ∑ F : Finset (Fin (2 * p)) with #F ≤ p,
              if IsGuidedKikuchiWalk ψ.hypergraph r S₀.1 ∅ F cs then
                walkGammaWeight ψ.hypergraph r S₀.1 cs else 0 :=
            sum_le_sum fun cs _ ↦ hcover cs
        _ = ∑ F : Finset (Fin (2 * p)) with #F ≤ p, ∑ cs : Fin (2 * p) → Fin m,
              if IsGuidedKikuchiWalk ψ.hypergraph r S₀.1 ∅ F cs then
                walkGammaWeight ψ.hypergraph r S₀.1 cs else 0 := sum_comm
        _ ≤ ∑ F : Finset (Fin (2 * p)) with #F ≤ p, ((p : ℝ) / d) ^ (2 * p - #F) := by
            refine sum_le_sum fun F hF ↦ ?_
            have hFp : #F ≤ p := (mem_filter.mp hF).2
            exact sum_guidedWalk_gammaWeight_le hm hqr hrn ψ.hypergraph (2 * p) S₀ ∅ F (by simpa)
        _ ≤ ∑ F : Finset (Fin (2 * p)) with #F ≤ p, ((p : ℝ) / d) ^ p := by
            refine sum_le_sum fun F hF ↦ ?_
            have hFp : #F ≤ p := (mem_filter.mp hF).2
            exact pow_le_pow_of_le_one (by positivity) hpd1 (by omega)
        _ = (#({F : Finset (Fin (2 * p)) | #F ≤ p} : Finset (Finset (Fin (2 * p)))) : ℝ) *
              ((p : ℝ) / d) ^ p := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (4 : ℝ) ^ p * ((p : ℝ) / d) ^ p := by
            have hcardF : (#({F : Finset (Fin (2 * p)) | #F ≤ p} :
                Finset (Finset (Fin (2 * p)))) : ℝ) ≤ (4 : ℝ) ^ p := by
              have hle : #({F : Finset (Fin (2 * p)) | #F ≤ p} :
                  Finset (Finset (Fin (2 * p)))) ≤ 4 ^ p := by
                calc _ ≤ #(univ : Finset (Finset (Fin (2 * p)))) := card_filter_le _ _
                  _ = 2 ^ (2 * p) := by simp
                  _ = 4 ^ p := by rw [pow_mul]; norm_num
              exact_mod_cast hle
            gcongr
        _ = (4 * (p : ℝ) / d) ^ p := by rw [← mul_pow, mul_div_assoc]
    nlinarith [mul_le_mul_of_nonneg_left hpart2 hη]
  calc ∑ S₀ : KikuchiVert n r, _
      ≤ ∑ _S₀ : KikuchiVert n r, ((4 * (p : ℝ) / d) ^ p + η) :=
        sum_le_sum fun S₀ _ ↦ hperS S₀
    _ = (n.choose r : ℝ) * ((4 * (p : ℝ) / d) ^ p + η) := by
        rw [sum_const, card_univ, card_kikuchiVert, nsmul_eq_mul]
    _ = (n.choose r : ℝ) * (4 * (p : ℝ) / d) ^ p + η * (n.choose r : ℝ) := by ring


end Papers.arxiv_2507_22265
