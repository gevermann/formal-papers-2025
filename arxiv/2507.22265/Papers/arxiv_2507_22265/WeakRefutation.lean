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

public import Cslib.Probability.PMF
public import Papers.arxiv_2507_22265.Defs
public import Papers.arxiv_2507_22265.KikuchiEven
public import Papers.arxiv_2507_22265.KikuchiOdd

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergraph Moore Bound and Weak Refutation (Theorem 12)

Formalizes the hypergraph Moore bound (existence of short even-sized even covers for all arities
`k ≥ 2`, even and odd) via our Kikuchi trace engines, greedy extraction of disjoint even covers,
the Case-1 counterexample at `γ = 0` to the literal `1 - 2γ` bound in `main.tex:780`, and the
sharp repair of **Theorem 12 (`thm: weak_refutation`, `main.tex:773-782`)**:
`Pr_{b ~ D}[H.xorVal b ≤ 1 - 1 / (8 * L)] ≥ 1 - 2 * γ - 4 * L / m` with `L = 4 * ⌈r * log n⌉₊`.
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Matrix Cslib Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators

/-! ### Even Covers and Cancellation of Odd-Parity Even-Sized Covers -/

/-- A subset of hyperedges `E : Finset (Fin m)` is an **even cover** of `H` if every vertex
`v : Fin n` belongs to an even number of hyperedges in `E`. -/
def IsEvenCover {k n m : ℕ} (H : UniformMultiHypergraph k n m) (E : Finset (Fin m)) : Prop :=
  ∀ v : Fin n, Even #{c ∈ E | v ∈ H.edges c}

/-- On any even cover `E`, the product of hyperedge characters `∏ c ∈ E, χ_{e_c}(x)` equals `1`
for every Boolean assignment `x : Fin n → Bool`. -/
theorem prod_chi_of_isEvenCover {k n m : ℕ} {H : UniformMultiHypergraph k n m}
    {E : Finset (Fin m)} (hE : IsEvenCover H E) (x : Fin n → Bool) :
    (∏ c ∈ E, chi ℝ (H.edges c) x) = 1 := by
  classical
  have h1 : (∏ c ∈ E, chi ℝ (H.edges c) x) =
      ∏ c ∈ E, ∏ v : Fin n, if v ∈ H.edges c then signVal (x v) else 1 := by
    refine prod_congr rfl fun c _ ↦ ?_
    rw [chi_eq_prod_signVal, ← prod_filter, filter_mem_eq_inter, univ_inter]
  rw [h1, prod_comm]
  refine prod_eq_one fun v _ ↦ ?_
  rw [prod_ite, prod_const_one, mul_one, prod_const]
  obtain ⟨q, hq⟩ := hE v
  rw [hq, ← two_mul, pow_mul, sq, signVal_mul_self, one_pow]

/-- If `E` is an **even-sized** even cover and `parityOn E b = true` (equivalently
`∏ c ∈ E, signVal (b c) = -1`), then for EVERY assignment `x`, the signed sum over `E` suffers at
least a `2`-clause cancellation: `|∑ c ∈ E, signVal (b c) * χ_{e_c}(x)| ≤ #E - 2`. -/
theorem abs_sum_le_sub_two_of_even_size_evenCover {k n m : ℕ} {H : UniformMultiHypergraph k n m}
    {E : Finset (Fin m)} (hE : IsEvenCover H E) (heven : Even #E)
    {b : Fin m → Bool} (hpar : parityOn E b = true) (x : Fin n → Bool) :
    |∑ c ∈ E, signVal (b c) * chi ℝ (H.edges c) x| ≤ (#E : ℝ) - 2 := by
  classical
  let f (c : Fin m) : ℝ := signVal (b c) * chi ℝ (H.edges c) x
  have hpm : ∀ c, f c = 1 ∨ f c = -1 := fun c ↦ by
    have habs : |f c| = 1 := by dsimp only [f]; rw [abs_mul, abs_signVal, abs_chi, mul_one]
    exact eq_or_eq_neg_of_abs_eq habs
  have hprod : (∏ c ∈ E, f c) = -1 := by
    dsimp only [f]
    rw [prod_mul_distrib, ← chi_eq_prod_signVal, chi_eq_signVal_parityOn, hpar, signVal_true,
      prod_chi_of_isEvenCover hE x, mul_one]
  have hex_neg : ∃ c₁ ∈ E, f c₁ = -1 := by
    by_contra hall
    push Not at hall
    have h1 : ∀ c ∈ E, f c = 1 := fun c hc ↦ (hpm c).resolve_right (hall c hc)
    rw [prod_eq_one h1] at hprod
    norm_num at hprod
  have hex_pos : ∃ c₂ ∈ E, f c₂ = 1 := by
    by_contra hall
    push Not at hall
    have h1 : ∀ c ∈ E, f c = -1 := fun c hc ↦ (hpm c).resolve_left (hall c hc)
    rw [prod_congr rfl h1, prod_const] at hprod
    obtain ⟨q, hq⟩ := heven
    rw [hq, ← two_mul, pow_mul] at hprod
    norm_num at hprod
  obtain ⟨c₁, hc₁, hf₁⟩ := hex_neg
  obtain ⟨c₂, hc₂, hf₂⟩ := hex_pos
  have hcne : c₁ ≠ c₂ := by intro h; rw [h, hf₂] at hf₁; norm_num at hf₁
  have hc₂' : c₂ ∈ E.erase c₁ := mem_erase.mpr ⟨hcne.symm, hc₂⟩
  have hsplit : (∑ c ∈ E, f c) = ∑ c ∈ (E.erase c₁).erase c₂, f c := by
    rw [← add_sum_erase E f hc₁, ← add_sum_erase (E.erase c₁) f hc₂', hf₁, hf₂]
    ring
  have hcard2 : 2 ≤ #E := by
    have hsub : ({c₁, c₂} : Finset (Fin m)) ⊆ E := by
      intro c hc
      rcases mem_insert.mp hc with rfl | hc'
      · exact hc₁
      · rw [mem_singleton.mp hc']; exact hc₂
    calc 2 = #({c₁, c₂} : Finset (Fin m)) := (card_pair hcne).symm
      _ ≤ #E := card_le_card hsub
  have hcard_er : #((E.erase c₁).erase c₂) = #E - 2 := by
    rw [card_erase_of_mem hc₂', card_erase_of_mem hc₁]
    omega
  calc |∑ c ∈ E, signVal (b c) * chi ℝ (H.edges c) x|
      = |∑ c ∈ (E.erase c₁).erase c₂, f c| := by rw [← hsplit]
    _ ≤ ∑ c ∈ (E.erase c₁).erase c₂, |f c| := abs_sum_le_sum_abs _ _
    _ = ∑ _c ∈ (E.erase c₁).erase c₂, (1 : ℝ) := by
        refine sum_congr rfl fun c _ ↦ ?_
        dsimp only [f]; rw [abs_mul, abs_signVal, abs_chi, mul_one]
    _ = (#((E.erase c₁).erase c₂) : ℝ) := by simp
    _ = (#E : ℝ) - 2 := by rw [hcard_er, Nat.cast_sub hcard2, Nat.cast_ofNat]

/-! ### Parity Helpers for Closed Kikuchi Walks -/

/-- Telescoping product for any sequence `f : Fin (L + 1) → ℝ` of `±1` signs. -/
private theorem prod_sign_telescope :
    ∀ {L : ℕ} (f : Fin (L + 1) → ℝ), (∀ i, f i * f i = 1) →
      (∏ u : Fin L, (f u.castSucc * f u.succ)) = f 0 * f (Fin.last L)
  | 0, f, hf => by simpa using (hf 0).symm
  | L + 1, f, hf => by
    rw [Fin.prod_univ_castSucc]
    have hcomm : ∀ i : Fin L, i.castSucc.succ = i.succ.castSucc := fun i ↦ Fin.ext rfl
    simp_rw [hcomm]
    rw [prod_sign_telescope (fun i : Fin (L + 1) ↦ f i.castSucc) (fun i ↦ hf i.castSucc)]
    have h0 : (0 : Fin (L + 1)).castSucc = (0 : Fin (L + 2)) := rfl
    have hlast : (Fin.last L : Fin (L + 1)).succ = Fin.last (L + 1) := Fin.ext (by simp)
    rw [h0, hlast]
    calc f 0 * f (Fin.last L).castSucc * (f (Fin.last L).castSucc * f (Fin.last (L + 1)))
        = f 0 * (f (Fin.last L).castSucc * f (Fin.last L).castSucc) * f (Fin.last (L + 1)) := by
          ring
      _ = f 0 * f (Fin.last (L + 1)) := by rw [hf _, mul_one]

/-- Character `chi ℝ A (fun w ↦ decide (w = v))` equals `signVal (decide (v ∈ A))`. -/
private theorem chi_indicator_eq_signVal {n : ℕ} (A : Finset (Fin n)) (v : Fin n) :
    chi ℝ A (fun w ↦ decide (w = v)) = signVal (decide (v ∈ A)) := by
  classical
  rw [chi_eq_prod_signVal]
  by_cases hv : v ∈ A
  · rw [← mul_prod_erase A _ hv, decide_eq_true_eq.mpr hv, decide_eq_true_eq.mpr rfl]
    have hrest : (∏ w ∈ A.erase v, signVal (decide (w = v))) = 1 :=
      prod_eq_one fun w hw ↦ by
        have hne : w ≠ v := (mem_erase.mp hw).1
        simp [hne]
    rw [hrest, mul_one]
  · rw [decide_eq_false hv]
    exact prod_eq_one fun w hw ↦ by
      have hne : w ≠ v := fun h ↦ hv (h ▸ hw)
      simp [hne]

/-- `chi ℝ E (fun c ↦ decide (P c))` equals `(-1) ^ #{c ∈ E | P c}`. -/
private theorem chi_decide_eq_neg_one_pow {m : ℕ} (E : Finset (Fin m)) (P : Fin m → Prop)
    [DecidablePred P] :
    chi ℝ E (fun c ↦ decide (P c)) = (-1 : ℝ) ^ #{c ∈ E | P c} := by
  rw [chi_eq_prod_signVal]
  have hterm : ∀ c : Fin m, signVal (decide (P c)) = if P c then (-1 : ℝ) else 1 := fun c ↦ by
    by_cases hc : P c <;> simp [hc]
  simp_rw [hterm, prod_ite, prod_const_one, mul_one, prod_const]

/-- If `(-1 : ℝ) ^ k = 1`, then `Even k`. -/
private theorem even_of_neg_one_pow_eq_one {k : ℕ} (h : (-1 : ℝ) ^ k = 1) : Even k := by
  by_contra hnot
  have hodd : Odd k := Nat.not_even_iff_odd.mp hnot
  rw [hodd.neg_one_pow] at h
  norm_num at h

/-- Any tuple `seq : Fin (2 * L) → Fin m` of even length has an even-sized `oddSupport`. -/
theorem even_card_oddSupport_of_even_len {m L : ℕ} (seq : Fin (2 * L) → Fin m) :
    Even #(oddSupport seq) := by
  have h := prod_signVal_eq_chi_oddSupport seq (fun _ ↦ true)
  have hlhs : (∏ _s : Fin (2 * L), signVal true) = (1 : ℝ) := by
    simp only [signVal_true, prod_const, card_univ, Fintype.card_fin, pow_mul]
    norm_num
  have hrhs : chi ℝ (oddSupport seq) (fun _ ↦ true) = (-1 : ℝ) ^ #(oddSupport seq) := by
    simp [chi_eq_prod_signVal]
  rw [hlhs, hrhs] at h
  exact even_of_neg_one_pow_eq_one h.symm

/-- Every closed even-arity Kikuchi walk produces an even cover `oddSupport cs`. -/
theorem isEvenCover_oddSupport_of_closed_even_walk {k n m ℓ : ℕ}
    {H : UniformMultiHypergraph k n m} {S₀ : Finset (Fin n)} {cs : Fin ℓ → Fin m}
    (hclosed : walkPath H S₀ cs (Fin.last ℓ) = S₀) :
    IsEvenCover H (oddSupport cs) := by
  classical
  intro v
  let x : Fin n → Bool := fun w ↦ decide (w = v)
  let bv : Fin m → Bool := fun c ↦ decide (v ∈ H.edges c)
  have htele : (∏ u : Fin ℓ, chi ℝ (H.edges (cs u)) x) = 1 := by
    have hchi_sq : ∀ S : Finset (Fin n), chi ℝ S x * chi ℝ S x = 1 := fun S ↦ by
      rw [chi_mul_chi, symmDiff_self, Finset.bot_eq_empty, chi_empty]
    have hstep : ∀ u : Fin ℓ,
        chi ℝ (H.edges (cs u)) x =
          chi ℝ (walkPath H S₀ cs u.castSucc) x * chi ℝ (walkPath H S₀ cs u.succ) x := by
      intro u
      rw [walkPath_succ, ← chi_mul_chi, ← mul_assoc, hchi_sq, one_mul]
    simp_rw [hstep]
    rw [prod_sign_telescope (fun i ↦ chi ℝ (walkPath H S₀ cs i) x) (fun i ↦ hchi_sq _),
      walkPath_zero, hclosed, hchi_sq]
  have hprod : (∏ u : Fin ℓ, chi ℝ (H.edges (cs u)) x) =
      (-1 : ℝ) ^ #{c ∈ oddSupport cs | v ∈ H.edges c} := by
    have h1 : ∀ u : Fin ℓ, chi ℝ (H.edges (cs u)) x = signVal (bv (cs u)) :=
      fun u ↦ chi_indicator_eq_signVal (H.edges (cs u)) v
    simp_rw [h1, prod_signVal_eq_chi_oddSupport]
    exact chi_decide_eq_neg_one_pow (oddSupport cs) (fun c ↦ v ∈ H.edges c)
  exact even_of_neg_one_pow_eq_one (hprod.symm.trans htele)

/-- Every valid closed odd-arity Kikuchi walk produces an even cover `oddSupport (oddPairFlat ps)`
because the shared bucket core `bkt.core` appears in BOTH clauses of every paired step! -/
theorem isEvenCover_oddSupport_of_closed_odd_walk {k n m r s Δ ℓ : ℕ}
    {H : UniformMultiHypergraph k n m} {bs : List (PeelBucket n m)}
    {G : OddLevelGoodPairs H bs s Δ (r := r)} {S₀ : Finset (Fin n × Bool)} (hS₀ : #S₀ = r)
    (hcore_sub : ∀ b ∈ bs, ∀ c ∈ b.clauses, b.core ⊆ H.edges c)
    {ps : Fin ℓ → OddPairIdx bs}
    (hclosed : IsValidClosedOddWalk G S₀ ps) :
    IsEvenCover H (oddSupport (oddPairFlat ps)) := by
  classical
  intro v
  let x : Fin n → Bool := fun w ↦ decide (w = v)
  let bv : Fin m → Bool := fun c ↦ decide (v ∈ H.edges c)
  let vert (i : Fin (ℓ + 1)) : OddKikuchiVert n r :=
    ⟨oddWalkPath H bs S₀ ps i, hclosed.card_path hS₀ i⟩
  have htele :
      (∏ u : Fin ℓ, (chi ℝ (H.edges (ps u).2.1) x * chi ℝ (H.edges (ps u).2.2) x)) = 1 := by
    have hstep : ∀ u : Fin ℓ,
        chi ℝ (H.edges (ps u).2.1) x * chi ℝ (H.edges (ps u).2.2) x =
          oddKikuchiLift x (vert u.castSucc) * oddKikuchiLift x (vert u.succ) := by
      intro u
      have hact := hclosed.active u
      have hsub1 : (bs.get (ps u).1).core ⊆ H.edges (ps u).2.1 :=
        hcore_sub _ (List.get_mem bs (ps u).1) (ps u).2.1 hact.fst_mem
      have hsub2 : (bs.get (ps u).1).core ⊆ H.edges (ps u).2.2 :=
        hcore_sub _ (List.get_mem bs (ps u).1) (ps u).2.2 (mem_of_mem_erase hact.snd_mem_erase)
      have hsplit : ∀ {c : Fin m}, (bs.get (ps u).1).core ⊆ H.edges c →
          chi ℝ (H.edges c) x =
            chi ℝ (trimEdge H (bs.get (ps u).1) c) x * chi ℝ (bs.get (ps u).1).core x := by
        intro c hsub
        rw [trimEdge_eq, chi_eq_prod_signVal, chi_eq_prod_signVal, chi_eq_prod_signVal,
          ← prod_union disjoint_sdiff_self_left, sdiff_union_of_subset hsub]
      rw [hsplit hsub1, hsplit hsub2]
      have hcancel :
          (chi ℝ (trimEdge H (bs.get (ps u).1) (ps u).2.1) x * chi ℝ (bs.get (ps u).1).core x) *
            (chi ℝ (trimEdge H (bs.get (ps u).1) (ps u).2.2) x * chi ℝ (bs.get (ps u).1).core x) =
          chi ℝ (trimEdge H (bs.get (ps u).1) (ps u).2.1) x *
            chi ℝ (trimEdge H (bs.get (ps u).1) (ps u).2.2) x := by
        have hsq : chi ℝ (bs.get (ps u).1).core x * chi ℝ (bs.get (ps u).1).core x = 1 := by
          rw [chi_mul_chi, symmDiff_self, Finset.bot_eq_empty, chi_empty]
        calc _ = (chi ℝ (trimEdge H (bs.get (ps u).1) (ps u).2.1) x *
                chi ℝ (trimEdge H (bs.get (ps u).1) (ps u).2.2) x) *
              (chi ℝ (bs.get (ps u).1).core x * chi ℝ (bs.get (ps u).1).core x) := by ring
          _ = _ := by rw [hsq, mul_one]
      rw [hcancel]
      exact (oddKikuchiLift_mul_eq_chi_trim H (bs.get (ps u).1) (ps u).2.1 (ps u).2.2 x
        (vert u.castSucc) (vert u.succ) (oddWalkPath_succ H bs S₀ ps u)).symm
    simp_rw [hstep]
    have hsq_lift : ∀ i : Fin (ℓ + 1), oddKikuchiLift x (vert i) * oddKikuchiLift x (vert i) = 1 :=
      fun i ↦ by
        have habs := abs_oddKikuchiLift x (vert i)
        rw [← sq, ← sq_abs, habs, one_pow]
    rw [prod_sign_telescope (fun i ↦ oddKikuchiLift x (vert i)) hsq_lift]
    have hlast_eq : vert (Fin.last ℓ) = vert 0 :=
      Subtype.ext (hclosed.closed.trans (oddWalkPath_zero _ _ _ _).symm)
    rw [hlast_eq]
    exact hsq_lift 0
  have hprod : (∏ u : Fin ℓ, (chi ℝ (H.edges (ps u).2.1) x * chi ℝ (H.edges (ps u).2.2) x)) =
      (-1 : ℝ) ^ #{c ∈ oddSupport (oddPairFlat ps) | v ∈ H.edges c} := by
    have h1 : ∀ u : Fin ℓ,
        chi ℝ (H.edges (ps u).2.1) x * chi ℝ (H.edges (ps u).2.2) x =
          signVal (bv (ps u).2.1) * signVal (bv (ps u).2.2) := fun u ↦ by
      rw [chi_indicator_eq_signVal, chi_indicator_eq_signVal]
    simp_rw [h1, ← prod_signVal_oddPairFlat, prod_signVal_eq_chi_oddSupport]
    exact chi_decide_eq_neg_one_pow (oddSupport (oddPairFlat ps)) (fun c ↦ v ∈ H.edges c)
  exact even_of_neg_one_pow_eq_one (hprod.symm.trans htele)

/-! ### Hypergraph Moore Bound for All Arities `k ≥ 2` -/

/-- Uniform distribution over `Fin m → Bool` has zero bias on every nonempty subset. -/
private theorem isKWiseSmallBias_uniform (m ℓ : ℕ) :
    IsKWiseSmallBias ℓ 0 (uniformOfFintype (Fin m → Bool)) := by
  intro S hS _
  have hne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hS
  unfold bias
  have hunif : ∀ b : Fin m → Bool,
      ((uniformOfFintype (Fin m → Bool)) b).toReal = ((2 : ℝ) ^ m)⁻¹ := by
    intro b
    simp [uniformOfFintype_apply]
  simp_rw [hunif, ← mul_sum, sum_chi, ite_eq_right hne, mul_zero, abs_zero]
  exact le_rfl

/-- **Hypergraph Moore Bound (Even and Odd Arities `k ≥ 2`)**:
For any `k ≥ 2`, `n ≥ 2`, `k ≤ r`, `8 * r ≤ n`, and any `k`-uniform multi-hypergraph `H` with
`m ≥ cRefute ^ k * 16 * n * log n * (n / r) ^ (k / 2 - 1)` edges, `H` contains a nonempty
**even-sized** even cover `E : Finset (Fin m)` of cardinality at most `4 * ⌈r * log n⌉₊`. -/
theorem exists_even_size_evenCover_of_dense {k n m r : ℕ}
    (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hkr : k ≤ r) (hrn : 8 * r ≤ n)
    (hm_ge : cRefute ^ k * 16 * (n : ℝ) * Real.log n * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) ≤ m)
    (H : UniformMultiHypergraph k n m) :
    ∃ E : Finset (Fin m), E.Nonempty ∧ Even #E ∧ #E ≤ 4 * ⌈(r : ℝ) * Real.log n⌉₊ ∧
      IsEvenCover H E := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hm_pos : 0 < m := by
    have hc_pos : 0 < cRefute ^ k := by rw [cRefute_eq]; positivity
    have hpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge
    exact_mod_cast hpos
  let b₀ : Fin m → Bool := fun _ ↦ false
  let D : PMF (Fin m → Bool) := uniformOfFintype (Fin m → Bool)
  let ψ : WeightedKXORScheme k n m :=
    { hypergraph := H, weights := fun _ ↦ 1, abs_weight_le_one := fun _ ↦ by norm_num }
  have hval_b₀ : ψ.val b₀ = 1 := by
    apply le_antisymm (ψ.val_le_one b₀)
    have hev : ψ.eval b₀ (fun _ ↦ false) = 1 := by
      rw [WeightedKXORScheme.eval_eq_sum_div]
      have hterm : ∀ c : Fin m,
          ψ.weights c * signVal (b₀ c) *
            chi ℝ (ψ.hypergraph.edges c) (fun _ ↦ false) = 1 := by
        intro c
        simp [ψ, b₀, chi_eq_prod_signVal]
      simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact div_self (by exact_mod_cast hm_pos.ne')
    have h1 := ψ.abs_eval_le_val b₀ (fun _ ↦ false)
    rwa [hev, abs_one] at h1
  by_cases heven : Even k
  · obtain ⟨q, hkq⟩ := heven
    have hkq2 : k = 2 * q := by omega
    subst hkq2
    have hq1 : 1 ≤ q := by omega
    let p := ⌈(r : ℝ) * Real.log n⌉₊
    have hp_pos : 0 < p := Nat.ceil_pos.mpr (mul_pos hr_pos hlog_pos)
    have hD : IsKWiseSmallBias (2 * p) 0 D := isKWiseSmallBias_uniform m (2 * p)
    -- `trace (B(b₀) ^ (2p)) ≥ (1/2) ^ (2p)` while `E_D[trace (B(b) ^ (2p))] < (1/2) ^ (2p)`
    have htr_b₀ : (1 / 2 : ℝ) ^ (2 * p) ≤
        ((evenKikuchiReweighted ψ r b₀) ^ (2 * p)).trace := by
      have h1 := evenKikuchi_val_le_two_mul_opNorm (r := r) hm_pos (by omega) (by omega) ψ b₀
      rw [hval_b₀] at h1
      have hnorm : (1 / 2 : ℝ) ≤ symmOpNorm (evenKikuchiReweighted ψ r b₀)
          (evenKikuchiReweighted_isHermitian ψ r b₀) := by linarith only [h1]
      exact (pow_le_pow_left₀ (by norm_num) hnorm (2 * p)).trans
        (symmOpNorm_pow_le_trace_pow (evenKikuchiReweighted_isHermitian ψ r b₀) hp_pos)
    have hm_even : 100 * Real.exp 102 * (n : ℝ) * Real.log n *
        ((n : ℝ) / (r : ℝ)) ^ (q - 1) * (1 / 2 : ℝ) ^ (-2 : ℤ) ≤ m := by
      have hexp_eq : ((n : ℝ) / r) ^ (((2 * q : ℕ) : ℝ) / 2 - 1) = ((n : ℝ) / r) ^ (q - 1) := by
        rw [← Real.rpow_natCast]
        congr 1
        rw [Nat.cast_sub hq1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
      rw [hexp_eq] at hm_ge
      have h100 : 100 * Real.exp 102 * 4 ≤ cRefute ^ (2 * q) * 16 := by
        have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
        have hexp : Real.exp 102 ≤ (3 : ℝ) ^ (102 : ℕ) := by
          calc Real.exp 102 = Real.exp ((102 : ℕ) * (1 : ℝ)) := by norm_num
            _ = (Real.exp 1) ^ (102 : ℕ) := Real.exp_nat_mul 1 102
            _ ≤ (3 : ℝ) ^ (102 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he 102
        have h35 : (3 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
        have h100' : (3 : ℝ) ^ (100 : ℕ) ≤ (2 : ℝ) ^ (160 : ℕ) := by
          calc (3 : ℝ) ^ (100 : ℕ) = ((3 : ℝ) ^ (5 : ℕ)) ^ (20 : ℕ) := by rw [← pow_mul]
            _ ≤ ((2 : ℝ) ^ (8 : ℕ)) ^ (20 : ℕ) := pow_le_pow_left₀ (by norm_num) h35 20
            _ = (2 : ℝ) ^ (160 : ℕ) := by rw [← pow_mul]
        have h200 : (100 : ℝ) * (3 : ℝ) ^ (102 : ℕ) * 4 ≤ (2 : ℝ) ^ (200 : ℕ) := by
          calc (100 : ℝ) * (3 : ℝ) ^ (102 : ℕ) * 4
              = (3 : ℝ) ^ (100 : ℕ) * (100 * 9 * 4) := by
                rw [show (102 : ℕ) = 100 + 2 by rfl, pow_add]; ring
            _ ≤ (2 : ℝ) ^ (160 : ℕ) * (2 : ℝ) ^ (40 : ℕ) :=
                mul_le_mul h100' (by norm_num) (by norm_num) (by positivity)
            _ = (2 : ℝ) ^ (200 : ℕ) := by rw [← pow_add]
        have hc : (2 : ℝ) ^ (200 : ℕ) ≤ cRefute ^ (2 * q) := by
          rw [cRefute_eq]; exact le_self_pow₀ (by norm_num) (by omega)
        nlinarith only [hexp, h200, hc]
      have h4 : (1 / 2 : ℝ) ^ (-2 : ℤ) = 4 := by norm_num
      rw [h4]
      calc 100 * Real.exp 102 * (n : ℝ) * Real.log n * ((n : ℝ) / r) ^ (q - 1) * 4
          = (100 * Real.exp 102 * 4) * (n : ℝ) * Real.log n * ((n : ℝ) / r) ^ (q - 1) := by ring
        _ ≤ (cRefute ^ (2 * q) * 16) * (n : ℝ) * Real.log n * ((n : ℝ) / r) ^ (q - 1) := by gcongr
        _ ≤ m := hm_ge
    have hd_pos : 0 < evenKikuchiAvgDeg n m r q :=
      evenKikuchiAvgDeg_pos hm_pos (by omega) (by omega)
    have hd_ge := evenKikuchiAvgDeg_ge (n := n) (m := m) (r := r) (q := q) hq1 hkr hrn
    have hp_le : (p : ℝ) ≤ 3 * ((r : ℝ) * Real.log n) := by
      have hceil := Nat.ceil_lt_add_one (mul_pos hr_pos hlog_pos).le
      have hln2 : (1 / 2 : ℝ) ≤ Real.log n :=
        (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
          (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
      nlinarith only [hceil, hln2, hr1]
    have hpd : (p : ℝ) ≤ evenKikuchiAvgDeg n m r q := by
      have h1 : (r : ℝ) / (n : ℝ) * ((n : ℝ) / (r : ℝ)) = 1 := by field_simp
      have hpow_split : ((r : ℝ) / n) ^ q * ((n : ℝ) / r) ^ (q - 1) = (r : ℝ) / n := by
        have hqeq : q = (q - 1) + 1 := by omega
        conv_lhs => rw [hqeq, pow_succ]
        have hinv : ((r : ℝ) / n) ^ (q - 1) * ((n : ℝ) / r) ^ (q - 1) = 1 := by
          rw [← mul_pow, h1, one_pow]
        calc ((r : ℝ) / n) ^ (q - 1) * ((r : ℝ) / n) * ((n : ℝ) / r) ^ (q - 1)
            = (((r : ℝ) / n) ^ (q - 1) * ((n : ℝ) / r) ^ (q - 1)) * ((r : ℝ) / n) := by ring
          _ = (r : ℝ) / n := by rw [hinv, one_mul]
      have hd_lb : 200 * Real.exp 102 * ((r : ℝ) * Real.log n) ≤ evenKikuchiAvgDeg n m r q := by
        have hmul := mul_le_mul_of_nonneg_left hm_even
          (show 0 ≤ (1 / 2 : ℝ) * ((r : ℝ) / n) ^ q by positivity)
        refine le_trans ?_ (hmul.trans hd_ge)
        have h4 : (1 / 2 : ℝ) ^ (-2 : ℤ) = 4 := by norm_num
        rw [h4]
        apply le_of_eq
        calc 200 * Real.exp 102 * ((r : ℝ) * Real.log n)
            = (1 / 2 : ℝ) * (100 * Real.exp 102 * (n : ℝ) * Real.log n * ((r : ℝ) / n) * 4) := by
              field_simp; ring
          _ = (1 / 2 : ℝ) * (100 * Real.exp 102 * (n : ℝ) * Real.log n *
                (((r : ℝ) / n) ^ q * ((n : ℝ) / r) ^ (q - 1)) * 4) := by rw [hpow_split]
          _ = (1 / 2 : ℝ) * ((r : ℝ) / n) ^ q *
                (100 * Real.exp 102 * (n : ℝ) * Real.log n * ((n : ℝ) / r) ^ (q - 1) * 4) := by
              ring
      have hexp1 : (1 : ℝ) ≤ Real.exp 102 := Real.one_le_exp (by norm_num)
      have hrlog_pos : 0 < (r : ℝ) * Real.log n := mul_pos hr_pos hlog_pos
      nlinarith only [hp_le, hd_lb, hexp1, hrlog_pos]
    have hexp_lt : (∑ b : Fin m → Bool, (D b).toReal *
        ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace) <
        ((evenKikuchiReweighted ψ r b₀) ^ (2 * p)).trace := by
      have hexp := evenKikuchi_expect_trace_pow_le hm_pos (by omega) (by omega) hp_pos le_rfl hD
        ψ hpd
      rw [zero_mul, add_zero] at hexp
      have hdiv : 4 * (p : ℝ) / evenKikuchiAvgDeg n m r q ≤ (1 / 2 : ℝ) ^ 2 * Real.exp (-101) := by
        have h1 : (r : ℝ) / (n : ℝ) * ((n : ℝ) / (r : ℝ)) = 1 := by field_simp
        have hpow_split : ((r : ℝ) / n) ^ q * ((n : ℝ) / r) ^ (q - 1) = (r : ℝ) / n := by
          have hqeq : q = (q - 1) + 1 := by omega
          conv_lhs => rw [hqeq, pow_succ]
          have hinv : ((r : ℝ) / n) ^ (q - 1) * ((n : ℝ) / r) ^ (q - 1) = 1 := by
            rw [← mul_pow, h1, one_pow]
          calc ((r : ℝ) / n) ^ (q - 1) * ((r : ℝ) / n) * ((n : ℝ) / r) ^ (q - 1)
              = (((r : ℝ) / n) ^ (q - 1) * ((n : ℝ) / r) ^ (q - 1)) * ((r : ℝ) / n) := by ring
            _ = (r : ℝ) / n := by rw [hinv, one_mul]
        have hd_lb : 200 * Real.exp 102 * ((r : ℝ) * Real.log n) ≤ evenKikuchiAvgDeg n m r q := by
          have hmul := mul_le_mul_of_nonneg_left hm_even
            (show 0 ≤ (1 / 2 : ℝ) * ((r : ℝ) / n) ^ q by positivity)
          refine le_trans ?_ (hmul.trans hd_ge)
          have h4 : (1 / 2 : ℝ) ^ (-2 : ℤ) = 4 := by norm_num
          rw [h4]
          apply le_of_eq
          calc 200 * Real.exp 102 * ((r : ℝ) * Real.log n)
              = (1 / 2 : ℝ) * (100 * Real.exp 102 * (n : ℝ) * Real.log n * ((r : ℝ) / n) * 4) := by
                field_simp; ring
            _ = (1 / 2 : ℝ) * (100 * Real.exp 102 * (n : ℝ) * Real.log n *
                  (((r : ℝ) / n) ^ q * ((n : ℝ) / r) ^ (q - 1)) * 4) := by rw [hpow_split]
            _ = (1 / 2 : ℝ) * ((r : ℝ) / n) ^ q *
                  (100 * Real.exp 102 * (n : ℝ) * Real.log n * ((n : ℝ) / r) ^ (q - 1) * 4) := by
                ring
        rw [div_le_iff₀ hd_pos, Real.exp_neg]
        have hexp_split : Real.exp 102 = Real.exp 1 * Real.exp 101 := by
          rw [← Real.exp_add]; norm_num
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have hstep : 4 * (p : ℝ) ≤ (1 / 2 : ℝ) ^ 2 * (Real.exp 101)⁻¹ *
            (200 * Real.exp 102 * ((r : ℝ) * Real.log n)) := by
          have heq : (1 / 2 : ℝ) ^ 2 * (Real.exp 101)⁻¹ *
              (200 * Real.exp 102 * ((r : ℝ) * Real.log n)) =
              50 * Real.exp 1 * ((r : ℝ) * Real.log n) := by
            rw [hexp_split]
            field_simp
            ring
          rw [heq]
          have hrlog_pos : 0 < (r : ℝ) * Real.log n := mul_pos hr_pos hlog_pos
          nlinarith only [hp_le, he1, hrlog_pos]
        exact hstep.trans (mul_le_mul_of_nonneg_left hd_lb (by positivity))
      have hpow_le : (n.choose r : ℝ) * (4 * (p : ℝ) / evenKikuchiAvgDeg n m r q) ^ p <
          (1 / 2 : ℝ) ^ (2 * p) := by
        have h1 : (4 * (p : ℝ) / evenKikuchiAvgDeg n m r q) ^ p ≤
            (1 / 2 : ℝ) ^ (2 * p) * (n : ℝ) ^ (-(101 * (r : ℝ))) := by
          calc (4 * (p : ℝ) / evenKikuchiAvgDeg n m r q) ^ p
              ≤ ((1 / 2 : ℝ) ^ 2 * Real.exp (-101)) ^ p :=
                pow_le_pow_left₀ (div_nonneg (by positivity) hd_pos.le) hdiv p
            _ = (1 / 2 : ℝ) ^ (2 * p) * Real.exp (-101) ^ p := by rw [mul_pow, ← pow_mul]
            _ ≤ (1 / 2 : ℝ) ^ (2 * p) * (n : ℝ) ^ (-(101 * (r : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (exp_neg_mul_pow_le_rpow (r := r) (p := p) hn (a := 101) (by norm_num)
                    (Nat.le_ceil _))
                  (by positivity)
        have hnr_lt1 : (n : ℝ) ^ r * (n : ℝ) ^ (-(101 * (r : ℝ))) < 1 := by
          rw [← Real.rpow_natCast (n : ℝ) r, ← Real.rpow_add hn_pos]
          have hneg : (r : ℝ) + -(101 * (r : ℝ)) < 0 := by linarith only [hr_pos]
          exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < n by omega)) hneg
        calc (n.choose r : ℝ) * (4 * (p : ℝ) / evenKikuchiAvgDeg n m r q) ^ p
            ≤ (n : ℝ) ^ r * ((1 / 2 : ℝ) ^ (2 * p) * (n : ℝ) ^ (-(101 * (r : ℝ)))) :=
              mul_le_mul (choose_le_pow_real n r) h1
                (pow_nonneg (div_nonneg (by positivity) hd_pos.le) _) (by positivity)
          _ = (1 / 2 : ℝ) ^ (2 * p) * ((n : ℝ) ^ r * (n : ℝ) ^ (-(101 * (r : ℝ)))) := by ring
          _ < (1 / 2 : ℝ) ^ (2 * p) * 1 := mul_lt_mul_of_pos_left hnr_lt1 (by positivity)
          _ = (1 / 2 : ℝ) ^ (2 * p) := mul_one _
      exact (hexp.trans_lt hpow_le).trans_le htr_b₀
    -- Compare walk expansions of `E_D[trace]` and `trace(b₀)` to extract `oddSupport cs ≠ ∅`
    have htr_eq : ∀ b : Fin m → Bool,
        ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace =
          ∑ S₀ : KikuchiVert n r, ∑ cs : Fin (2 * p) → Fin m,
            if IsValidClosedKikuchiWalk H r S₀.1 cs then
              walkGammaWeight H r S₀.1 cs * ∏ s : Fin (2 * p), signVal (b (cs s))
            else 0 := by
      intro b
      rw [evenKikuchiReweighted_eq, trace_reweightMatrix_pow
        (fun S ↦ evenKikuchiGamma_pos hm_pos (by omega) (by omega) H S),
        evenKikuchi_trace_eq_sum_walks (by omega) ψ b]
      refine sum_congr rfl fun S₀ _ ↦ sum_congr rfl fun cs _ ↦ ?_
      simp [ψ]
    have hdiff : ∃ (S₀ : KikuchiVert n r) (cs : Fin (2 * p) → Fin m),
        IsValidClosedKikuchiWalk H r S₀.1 cs ∧ oddSupport cs ≠ ∅ := by
      by_contra hnone
      push Not at hnone
      have heq_all : ∀ b : Fin m → Bool,
          ((evenKikuchiReweighted ψ r b) ^ (2 * p)).trace =
            ((evenKikuchiReweighted ψ r b₀) ^ (2 * p)).trace := by
        intro b
        rw [htr_eq b, htr_eq b₀]
        refine sum_congr rfl fun S₀ _ ↦ sum_congr rfl fun cs _ ↦ ?_
        by_cases hvc : IsValidClosedKikuchiWalk H r S₀.1 cs
        · rw [ite_eq_left hvc, ite_eq_left hvc]
          have hodd := hnone S₀ cs hvc
          simp only [prod_signVal_eq_chi_oddSupport, hodd, chi_empty]
        · rw [ite_eq_right hvc, ite_eq_right hvc]
      simp_rw [heq_all, ← sum_mul, sum_toReal, one_mul] at hexp_lt
      exact lt_irrefl _ hexp_lt
    obtain ⟨S₀, cs, hvc, hne⟩ := hdiff
    refine ⟨oddSupport cs, nonempty_iff_ne_empty.mpr hne, even_card_oddSupport_of_even_len cs, ?_,
      isEvenCover_oddSupport_of_closed_even_walk hvc.closed⟩
    exact (card_oddSupport_le cs).trans (by omega)
  · -- Odd arity `k ≥ 3`
    have hk3 : 3 ≤ k := by
      by_contra hlt
      have hk2' : k = 2 := by omega
      exact heven ⟨1, by omega⟩
    have hr3 : 3 ≤ r := by omega
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hlog_ge : (69 / 100 : ℝ) < Real.log n :=
      hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    have hrlog_ge2 : (2 : ℝ) < (r : ℝ) * Real.log n := by
      have hr3R : (3 : ℝ) ≤ r := by exact_mod_cast hr3
      nlinarith only [hr3R, hlog_ge]
    let M := ⌈(r : ℝ) * Real.log n⌉₊
    have hM_ge3 : 3 ≤ M := by
      have h1 : (2 : ℝ) < (M : ℝ) := hrlog_ge2.trans_le (Nat.le_ceil _)
      have h2 : 2 < M := by exact_mod_cast h1
      omega
    let p := M / 2
    have hp_pos : 0 < p := by omega
    have hp_ge : (r : ℝ) * Real.log n / 3 ≤ (p : ℝ) := by
      have h1 : (r : ℝ) * Real.log n ≤ (M : ℝ) := Nat.le_ceil _
      have h2 : (M : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast (show M ≤ 3 * p by omega)
      linarith only [h1, h2]
    have hp_le : (p : ℝ) ≤ (r : ℝ) * Real.log n := by
      have hM_lt : (M : ℝ) < (r : ℝ) * Real.log n + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2pR : 2 * (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 2 * p ≤ M by omega)
      linarith only [hM_lt, h2pR, hrlog_ge2]
    -- Build peeling decomposition & good pairs at `ε = 1 / 2`
    let ε : ℝ := 1 / 2
    have hε : 0 < ε := by norm_num
    have hε1 : ε ≤ 1 := by norm_num
    let τ_base := max 2 ⌈64 / ε ^ 2⌉₊
    have hτb2 : 2 ≤ τ_base := le_max_left _ _
    have hτb1 : 1 ≤ τ_base := by omega
    have hτb_ge : 64 / ε ^ 2 ≤ (τ_base : ℝ) := by
      have hleN : ⌈64 / ε ^ 2⌉₊ ≤ τ_base := le_max_right 2 ⌈64 / ε ^ 2⌉₊
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hleN)
    let τ := oddPeelThreshold k n r τ_base
    obtain ⟨P⟩ := exists_oddPeelDecomp H τ (one_le_oddPeelThreshold k n r τ_base)
    have hexG : ∀ t ∈ Icc 1 (k - 1),
        Nonempty (OddLevelGoodPairs H (P.buckets t) (k - t) (oddDegreeCap k τ_base) (r := r)) := by
      intro t ht
      exact exists_oddLevelGoodPairs hτb1 (by omega) (by omega) (by omega)
        (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 (by have := (mem_Icc.mp ht).1; omega) P
    let G : ∀ t ∈ Icc 1 (k - 1),
        OddLevelGoodPairs H (P.buckets t) (k - t) (oddDegreeCap k τ_base) (r := r) :=
      fun t ht ↦ Classical.choice (hexG t ht)
    -- Verify `hleft` at `ε = 1 / 2`
    have hm_odd : cRefute ^ k * (n : ℝ) * Real.log n *
        ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) / ε ^ 4 ≤ m := by
      have h16 : (1 / 2 : ℝ) ^ 4 = (16 : ℝ)⁻¹ := by norm_num
      dsimp only [ε]; rw [h16, div_inv_eq_mul]
      linarith only [hm_ge]
    have hleft : (#P.leftover : ℝ) / m ≤ ε / 8 := by
      have h1 : (#P.leftover : ℝ) ≤ (n : ℝ) * (τ 1 : ℝ) := by
        exact_mod_cast P.card_leftover_le (by omega)
      have h2 : (τ 1 : ℝ) ≤ 2 * (τ_base : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) := by
        have hle := oddPeelThreshold_le (k := k) (n := n) (r := r) (w := 1) hτb1 (by omega)
          (by omega)
        have hpos_exp : (0 : ℝ) ≤ (k : ℝ) / 2 - 1 := by
          have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
          linarith only [hk3R]
        have hmax : max (0 : ℝ) ((k : ℝ) / 2 - ((1 : ℕ) : ℝ)) = (k : ℝ) / 2 - 1 := by
          rw [Nat.cast_one, max_eq_right hpos_exp]
        rwa [hmax] at hle
      have hτ_le : (τ_base : ℝ) ≤ 256 := by
        have h256 : 64 / ε ^ 2 = (256 : ℝ) := by dsimp only [ε]; norm_num
        dsimp only [τ_base]
        rw [h256]
        have hceil256 : ⌈(256 : ℝ)⌉₊ = 256 := by norm_num
        rw [hceil256]
        norm_num
      have hc1 : (2 : ℝ) ^ (200 : ℕ) ≤ cRefute ^ k := by
        rw [cRefute_eq]; exact le_self_pow₀ (by norm_num) (by omega)
      have h512 : (512 : ℝ) ≤ (ε / 8) * (cRefute ^ k * 16 * Real.log n) := by
        dsimp only [ε]
        nlinarith only [hc1, hlog_ge]
      rw [div_le_iff₀ (by exact_mod_cast hm_pos)]
      calc (#P.leftover : ℝ) ≤ (n : ℝ) * (2 * (τ_base : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
        _ ≤ (n : ℝ) * (2 * 256 * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) := by gcongr
        _ = 512 * (n : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) := by ring
        _ ≤ ((ε / 8) * (cRefute ^ k * 16 * Real.log n)) * (n : ℝ) *
              ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) := by gcongr
        _ = (ε / 8) * (cRefute ^ k * 16 * (n : ℝ) * Real.log n *
              ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) := by ring
        _ ≤ (ε / 8) * m := by gcongr
    -- Since `ψ.val b₀ = 1 > 1 / 2 = ε`, some level `t` violates the spectral bound!
    have hex_t : ∃ (t : ℕ) (ht : t ∈ Icc 1 (k - 1)),
        0 < (P.buckets t).length ∧
        oddLevelThresh k m #(P.levelEdges t) ε < 1 ∧
        (oddLevelThresh k m #(P.levelEdges t) ε) ^ (2 * p) <
          ((oddKikuchiReweighted ψ (G t ht) (τ t) b₀) ^ (2 * p)).trace := by
      by_contra hnone
      push Not at hnone
      have hval_le : ψ.val b₀ ≤ ε := by
        refine oddKikuchi_val_le_of_spectral_bounds hm_pos hk3 (by omega) (by omega) (by omega)
          (by omega) hε hε1 hτb_ge hτb2 P G hleft fun t ht hLpos hlam_lt ↦ ?_
        have htr := hnone t ht hLpos hlam_lt
        have hnp := symmOpNorm_pow_le_trace_pow
          (oddKikuchiReweighted_isHermitian ψ (G t ht) (τ t) b₀) hp_pos
        exact le_of_pow_le_pow_left₀ (by omega) (oddLevelThresh_pos hε).le (hnp.trans htr)
      rw [hval_b₀] at hval_le
      dsimp only [ε] at hval_le
      linarith only [hval_le]
    obtain ⟨t, ht, hLpos, hlam_lt, htr_b₀⟩ := hex_t
    have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
    have htk : t ≤ k - 1 := (mem_Icc.mp ht).2
    have hτt2 : 2 ≤ τ t := hτb2.trans (base_le_oddPeelThreshold (by omega) (by omega))
    have hgood : 0 < oddGoodMult n r (k - t) :=
      oddGoodMult_pos (four_le_oddBalMult (by omega) (by omega) (by omega) (by omega) (by omega))
    have hMt_pos : 0 < #(P.levelEdges t) := by
      rw [P.card_levelEdges ht1 htk]
      have : 0 < τ t := by omega
      positivity
    let lam := oddLevelThresh k m #(P.levelEdges t) ε
    have hlam_pos : 0 < lam := oddLevelThresh_pos hε
    let d := oddKikuchiAvgDeg (P.buckets t).length (τ t) n r (k - t)
    let Δ := oddDegreeCap k τ_base
    have hd_pos : 0 < d := oddKikuchiAvgDeg_pos hLpos hτt2 hgood (by omega)
    have hΔ_pos : (0 : ℝ) < Δ := by
      dsimp only [Δ]; rw [oddDegreeCap_eq]
      have : (0 : ℝ) < τ_base := by exact_mod_cast hτb1
      positivity
    -- Show `E_D[trace] < lam ^ (2 * p) < trace(b₀)`
    have hc_ge : (32 : ℝ) * 256 * 4096 * (k : ℝ) * (288 : ℝ) ^ k * Real.exp 306 ≤ cRefute ^ k := by
      have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
      have h288_le : (288 : ℝ) ^ k ≤ (512 : ℝ) ^ k :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have hexp306 : Real.exp 306 ≤ (2 : ℝ) ^ (500 : ℕ) := by
        have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
        have h35 : (3 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
        have h305 : (3 : ℝ) ^ (305 : ℕ) ≤ (2 : ℝ) ^ (488 : ℕ) := by
          calc (3 : ℝ) ^ (305 : ℕ) = ((3 : ℝ) ^ (5 : ℕ)) ^ (61 : ℕ) := by rw [← pow_mul]
            _ ≤ ((2 : ℝ) ^ (8 : ℕ)) ^ (61 : ℕ) := pow_le_pow_left₀ (by norm_num) h35 61
            _ = (2 : ℝ) ^ (488 : ℕ) := by rw [← pow_mul]
        calc Real.exp 306 = Real.exp ((306 : ℕ) * (1 : ℝ)) := by norm_num
          _ = (Real.exp 1) ^ (306 : ℕ) := Real.exp_nat_mul 1 306
          _ ≤ (3 : ℝ) ^ (306 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he 306
          _ = (3 : ℝ) ^ (305 : ℕ) * 3 := by rw [pow_succ]
          _ ≤ (2 : ℝ) ^ (488 : ℕ) * (2 : ℝ) ^ (12 : ℕ) :=
              mul_le_mul h305 (by norm_num) (by norm_num) (by positivity)
          _ = (2 : ℝ) ^ (500 : ℕ) := by rw [← pow_add]
      have hpow_comb : (32 : ℝ) * 256 * 4096 * (2 : ℝ) ^ k * (512 : ℝ) ^ k * (2 : ℝ) ^ (500 : ℕ) ≤
          cRefute ^ k := by
        rw [cRefute_eq]
        rw [show (32 : ℝ) * 256 * 4096 = (2 : ℝ) ^ (25 : ℕ) by norm_num,
          show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num, ← pow_mul, ← pow_mul]
        have hlhs : (2 : ℝ) ^ (25 : ℕ) * (2 : ℝ) ^ k * (2 : ℝ) ^ (9 * k) * (2 : ℝ) ^ (500 : ℕ) =
            (2 : ℝ) ^ (525 + 10 * k) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        rw [hlhs]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (32 : ℝ) * 256 * 4096 * (k : ℝ) * (288 : ℝ) ^ k * Real.exp 306
          ≤ (32 : ℝ) * 256 * 4096 * (2 : ℝ) ^ k * (512 : ℝ) ^ k * (2 : ℝ) ^ (500 : ℕ) := by gcongr
        _ ≤ cRefute ^ k := hpow_comb
    have hnum_le : 32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
        ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4) ≤ Real.exp (-306) * (m : ℝ) := by
      have hsplit_nr : (r : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2) =
          (n : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) := by
        have h1 : ((n : ℝ) / r) ^ ((k : ℝ) / 2) =
            ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) * ((n : ℝ) / r) := by
          calc ((n : ℝ) / r) ^ ((k : ℝ) / 2)
              = ((n : ℝ) / r) ^ (((k : ℝ) / 2 - 1) + 1) := by congr 1; ring
            _ = ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) * ((n : ℝ) / r) ^ (1 : ℝ) :=
                Real.rpow_add (by positivity) _ _
            _ = ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) * ((n : ℝ) / r) := by rw [Real.rpow_one]
        rw [h1]
        have hcancel : (r : ℝ) * ((n : ℝ) / r) = (n : ℝ) := mul_div_cancel₀ _ hr_pos.ne'
        calc (r : ℝ) * (((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) * ((n : ℝ) / r))
            = ((r : ℝ) * ((n : ℝ) / r)) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) := by ring
          _ = (n : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) := by rw [hcancel]
      have hbound1 : 32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
          ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4) * Real.exp 306 ≤ (m : ℝ) := by
        calc _ ≤ 32 * ((r : ℝ) * Real.log n) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
                ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4) * Real.exp 306 := by gcongr
          _ = ((32 : ℝ) * 256 * 4096 * (k : ℝ) * (288 : ℝ) ^ k * Real.exp 306) *
                ((r : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2)) * Real.log n / ε ^ 4 := by ring
          _ = ((32 : ℝ) * 256 * 4096 * (k : ℝ) * (288 : ℝ) ^ k * Real.exp 306) *
                ((n : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) * Real.log n / ε ^ 4 := by
                rw [hsplit_nr]
          _ ≤ cRefute ^ k * ((n : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) * Real.log n / ε ^ 4 := by
                gcongr
          _ = cRefute ^ k * (n : ℝ) * Real.log n * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) / ε ^ 4 := by
                ring
          _ ≤ m := hm_odd
      rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 306)]
      exact hbound1
    have hratio_d := oddKikuchiAvgDeg_div_cap_ge hτb2 hk3 (by omega) (by omega) (by omega) ht1 htk P
    have hMt_lam := mul_oddLevelThresh_sq_ge (m := m) (show 1 ≤ k by omega) hMt_pos hε
    have hrn_inv : ((r : ℝ) / n) ^ ((k : ℝ) / 2) = (((n : ℝ) / r) ^ ((k : ℝ) / 2))⁻¹ := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    have hd_lam_ge : ((m : ℝ) / k) * (ε ^ 4 / 4096) / (256 * (288 : ℝ) ^ k) *
        ((r : ℝ) / n) ^ ((k : ℝ) / 2) ≤ (d / (Δ : ℝ)) * lam ^ 2 := by
      calc ((m : ℝ) / k) * (ε ^ 4 / 4096) / (256 * (288 : ℝ) ^ k) *
            ((r : ℝ) / n) ^ ((k : ℝ) / 2)
          ≤ (#(P.levelEdges t) : ℝ) * lam ^ 2 / (256 * (288 : ℝ) ^ k) *
              ((r : ℝ) / n) ^ ((k : ℝ) / 2) := by gcongr
        _ = (#(P.levelEdges t) : ℝ) / (256 * (288 : ℝ) ^ k) *
              ((r : ℝ) / n) ^ ((k : ℝ) / 2) * lam ^ 2 := by ring
        _ ≤ (d / (Δ : ℝ)) * lam ^ 2 := by gcongr
    have h8pd : 8 * (p : ℝ) * (Δ : ℝ) ≤ d := by
      have hlam_sq_le1 : lam ^ 2 ≤ 1 := by nlinarith only [hlam_pos, hlam_lt]
      have hm_rat : 32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
          ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4) ≤ (m : ℝ) :=
        hnum_le.trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
          (Real.exp_le_one_iff.mpr (by norm_num)))
      have h1 : 8 * (p : ℝ) ≤ d / (Δ : ℝ) := by
        have h2 : 8 * (p : ℝ) ≤ ((m : ℝ) / k) * (ε ^ 4 / 4096) / (256 * (288 : ℝ) ^ k) *
            ((r : ℝ) / n) ^ ((k : ℝ) / 2) := by
          rw [hrn_inv]
          have hdiv : 32 * (p : ℝ) ≤
              (m : ℝ) / ((256 * (288 : ℝ) ^ k) * (k : ℝ) *
                ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4)) := by
            rw [le_div_iff₀ (by positivity)]; linarith only [hm_rat]
          have heq : (m : ℝ) / ((256 * (288 : ℝ) ^ k) * (k : ℝ) *
                ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4)) =
              ((m : ℝ) / k) * (ε ^ 4 / 4096) / (256 * (288 : ℝ) ^ k) *
                (((n : ℝ) / r) ^ ((k : ℝ) / 2))⁻¹ := by field_simp
          linarith only [hdiv, heq, show (0 : ℝ) ≤ p by positivity]
        calc 8 * (p : ℝ) ≤ (d / (Δ : ℝ)) * lam ^ 2 := h2.trans hd_lam_ge
          _ ≤ (d / (Δ : ℝ)) * 1 := mul_le_mul_of_nonneg_left hlam_sq_le1 (by positivity)
          _ = d / (Δ : ℝ) := mul_one _
      rwa [le_div_iff₀ hΔ_pos] at h1
    have hD_odd : IsKWiseSmallBias (4 * p) 0 D := isKWiseSmallBias_uniform m (4 * p)
    have htrace_exp := oddKikuchi_expect_trace_pow_le hLpos hτt2 hgood (by omega) hp_pos
      (P.buckets_disjoint t) le_rfl hD_odd ψ (G t ht) h8pd
    rw [zero_mul, add_zero] at htrace_exp
    have hexp_lt : (∑ b : Fin m → Bool, (D b).toReal *
        ((oddKikuchiReweighted ψ (G t ht) (τ t) b) ^ (2 * p)).trace) <
        ((oddKikuchiReweighted ψ (G t ht) (τ t) b₀) ^ (2 * p)).trace := by
      have hratio_le : 32 * (p : ℝ) * (Δ : ℝ) / d ≤ lam ^ 2 * Real.exp (-306) := by
        have h1 : 32 * (p : ℝ) * (Δ : ℝ) / d / lam ^ 2 ≤ Real.exp (-306) := by
          have hlhs : 32 * (p : ℝ) * (Δ : ℝ) / d / lam ^ 2 =
              32 * (p : ℝ) / ((d / (Δ : ℝ)) * lam ^ 2) := by field_simp
          have hrhs : (32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
                ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4)) / (m : ℝ) =
              32 * (p : ℝ) / (((m : ℝ) / k) * (ε ^ 4 / 4096) / (256 * (288 : ℝ) ^ k) *
                ((r : ℝ) / n) ^ ((k : ℝ) / 2)) := by
            rw [hrn_inv]; field_simp
          have hdiv_e : (32 * (p : ℝ) * (256 * (288 : ℝ) ^ k) * (k : ℝ) *
              ((n : ℝ) / r) ^ ((k : ℝ) / 2) * (4096 / ε ^ 4)) / (m : ℝ) ≤ Real.exp (-306) := by
            rw [div_le_iff₀ (by exact_mod_cast hm_pos)]; exact hnum_le
          rw [hlhs]
          exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hd_lam_ge).trans
            (hrhs ▸ hdiv_e)
        rw [div_le_iff₀ (pow_pos hlam_pos 2)] at h1
        linarith only [h1]
      have h2n_ch : ((2 * n).choose r : ℝ) ≤ (n : ℝ) ^ (2 * r) := by
        have h1 : ((2 * n).choose r : ℝ) ≤ (2 * (n : ℝ)) ^ r := by
          simpa using choose_le_pow_real (2 * n) r
        have h2n : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith only [hn2]
        exact h1.trans ((pow_le_pow_left₀ (by positivity) h2n r).trans_eq (pow_mul _ 2 r).symm)
      have hexp_p : Real.exp (-306) ^ p ≤ (n : ℝ) ^ (-(102 * (r : ℝ))) := by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hn_pos]
        apply Real.exp_le_exp.mpr; nlinarith only [hp_ge]
      have hnr_lt1 : (n : ℝ) ^ (2 * r) * (n : ℝ) ^ (-(102 * (r : ℝ))) < 1 := by
        rw [← Real.rpow_natCast (n : ℝ) (2 * r), ← Real.rpow_add hn_pos]
        have hneg : ((2 * r : ℕ) : ℝ) + -(102 * (r : ℝ)) < 0 := by
          push_cast; linarith only [hr_pos]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < n by omega)) hneg
      have hlt_lam : ((2 * n).choose r : ℝ) * (32 * (p : ℝ) * (Δ : ℝ) / d) ^ p < lam ^ (2 * p) := by
        calc ((2 * n).choose r : ℝ) * (32 * (p : ℝ) * (Δ : ℝ) / d) ^ p
            ≤ (n : ℝ) ^ (2 * r) * (lam ^ 2 * Real.exp (-306)) ^ p :=
              mul_le_mul h2n_ch (pow_le_pow_left₀ (by positivity) hratio_le p)
                (by positivity) (by positivity)
          _ = lam ^ (2 * p) * ((n : ℝ) ^ (2 * r) * Real.exp (-306) ^ p) := by
              rw [mul_pow, ← pow_mul]; ring
          _ ≤ lam ^ (2 * p) * ((n : ℝ) ^ (2 * r) * (n : ℝ) ^ (-(102 * (r : ℝ)))) := by gcongr
          _ < lam ^ (2 * p) * 1 := mul_lt_mul_of_pos_left hnr_lt1 (pow_pos hlam_pos (2 * p))
          _ = lam ^ (2 * p) := mul_one _
      exact (htrace_exp.trans_lt hlt_lam).trans htr_b₀
    -- Compare walk expansions at `b₀` vs `E_D` to find `oddSupport (oddPairFlat ps) ≠ ∅`
    have htr_eq : ∀ b : Fin m → Bool,
        ((oddKikuchiReweighted ψ (G t ht) (τ t) b) ^ (2 * p)).trace =
          ∑ S₀ : OddKikuchiVert n r, ∑ ps : Fin (2 * p) → OddPairIdx (P.buckets t),
            if IsValidClosedOddWalk (G t ht) S₀.1 ps then
              oddWalkGammaWeight (G t ht) (τ t) S₀.1 ps *
                ∏ i : Fin (2 * (2 * p)), signVal (b (oddPairFlat ps i))
            else 0 := by
      intro b
      rw [oddKikuchiReweighted_eq, trace_reweightMatrix_pow
        (fun S ↦ oddKikuchiGamma_pos hLpos hτt2 hgood (by omega) (G t ht) S),
        oddKikuchi_trace_eq_sum_walks (by omega) ψ (G t ht) b]
      refine sum_congr rfl fun S₀ _ ↦ sum_congr rfl fun ps _ ↦ ?_
      simp [ψ, prod_signVal_oddPairFlat]
    have hdiff : ∃ (S₀ : OddKikuchiVert n r) (ps : Fin (2 * p) → OddPairIdx (P.buckets t)),
        IsValidClosedOddWalk (G t ht) S₀.1 ps ∧ oddSupport (oddPairFlat ps) ≠ ∅ := by
      by_contra hnone
      push Not at hnone
      have heq_all : ∀ b : Fin m → Bool,
          ((oddKikuchiReweighted ψ (G t ht) (τ t) b) ^ (2 * p)).trace =
            ((oddKikuchiReweighted ψ (G t ht) (τ t) b₀) ^ (2 * p)).trace := by
        intro b
        rw [htr_eq b, htr_eq b₀]
        refine sum_congr rfl fun S₀ _ ↦ sum_congr rfl fun ps _ ↦ ?_
        by_cases hvc : IsValidClosedOddWalk (G t ht) S₀.1 ps
        · rw [ite_eq_left hvc, ite_eq_left hvc]
          have hodd := hnone S₀ ps hvc
          simp only [prod_signVal_eq_chi_oddSupport, hodd, chi_empty]
        · rw [ite_eq_right hvc, ite_eq_right hvc]
      simp_rw [heq_all, ← sum_mul, sum_toReal, one_mul] at hexp_lt
      exact lt_irrefl _ hexp_lt
    obtain ⟨S₀, ps, hvc, hne⟩ := hdiff
    refine ⟨oddSupport (oddPairFlat ps), nonempty_iff_ne_empty.mpr hne,
      even_card_oddSupport_of_even_len (oddPairFlat ps), ?_,
      isEvenCover_oddSupport_of_closed_odd_walk S₀.2 (P.core_subset t ht1 htk) hvc⟩
    exact (card_oddSupport_le (oddPairFlat ps)).trans (by omega)

/-! ### Greedy Disjoint Even-Cover Extraction and Theorem 12 (`thm: weak_refutation`) -/

/-- Greedy extraction of pairwise-disjoint nonempty even-sized even covers of size `≤ L` from
any dense `k`-uniform multi-hypergraph `H`. -/
theorem exists_disjoint_evenCovers {k n m r : ℕ}
    (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hkr : k ≤ r) (hrn : 8 * r ≤ n)
    (H : UniformMultiHypergraph k n m)
    (hm_ge : 2 * (cRefute ^ k * 16 * (n : ℝ) * Real.log n *
      ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) ≤ m) :
    let L := 4 * ⌈(r : ℝ) * Real.log n⌉₊
    ∃ (M : ℕ) (E : Fin M → Finset (Fin m)),
      (m : ℝ) / (2 * (L : ℝ)) ≤ M ∧
      (∀ j, (E j).Nonempty) ∧
      (∀ j, Even #(E j)) ∧
      (∀ j, #(E j) ≤ L) ∧
      (∀ j, IsEvenCover H (E j)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (E j₁) (E j₂)) := by
  classical
  intro L
  let thresh : ℝ := cRefute ^ k * 16 * (n : ℝ) * Real.log n * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1)
  have hL_pos : 0 < L := by
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hceil : 0 < ⌈(r : ℝ) * Real.log n⌉₊ := Nat.ceil_pos.mpr (mul_pos hr hlog)
    dsimp only [L]; omega
  -- Strong induction on `#rem` extracting disjoint even covers inside `rem` while `#rem ≥ thresh`
  have hrec : ∀ (N : ℕ) (rem : Finset (Fin m)), #rem ≤ N →
      ∃ (M : ℕ) (E : Fin M → Finset (Fin m)),
        (#rem : ℝ) - thresh ≤ (M : ℝ) * (L : ℝ) ∧
        (∀ j, E j ⊆ rem) ∧ (∀ j, (E j).Nonempty) ∧ (∀ j, Even #(E j)) ∧
        (∀ j, #(E j) ≤ L) ∧ (∀ j, IsEvenCover H (E j)) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (E j₁) (E j₂)) := by
    intro N
    induction N with
    | zero =>
      intro rem hrem
      have h0 : #rem = 0 := by omega
      refine ⟨0, fun j ↦ Fin.elim0 j, ?_, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        fun j ↦ Fin.elim0 j⟩
      have hth_nn : 0 ≤ thresh := by
        dsimp only [thresh]; rw [cRefute_eq]
        have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
        positivity
      rw [h0, Nat.cast_zero, zero_mul]
      linarith only [hth_nn]
    | succ N ih =>
      intro rem hrem
      by_cases hdense : thresh ≤ (#rem : ℝ)
      · -- Apply Moore bound to the sub-hypergraph restricted to `rem`
        let eRem : Fin #rem ≃ rem := (Finset.equivFin rem).symm
        let Hrem : UniformMultiHypergraph k n #rem :=
          { edges := fun i ↦ H.edges (eRem i).1
            card_eq := fun i ↦ H.card_eq (eRem i).1 }
        obtain ⟨E', hne', hev', hle', hcov'⟩ :=
          exists_even_size_evenCover_of_dense hn hk2 hkr hrn hdense Hrem
        let E₀ : Finset (Fin m) := E'.image (fun i ↦ (eRem i).1)
        have hinj : Function.Injective (fun i : Fin #rem ↦ (eRem i).1) :=
          Subtype.val_injective.comp eRem.injective
        have hE₀_card : #E₀ = #E' := card_image_of_injective E' hinj
        have hE₀_sub : E₀ ⊆ rem := by
          intro c hc
          obtain ⟨i, _, rfl⟩ := mem_image.mp hc
          exact (eRem i).2
        have hE₀_ne : E₀.Nonempty := hne'.image _
        have hE₀_ev : Even #E₀ := hE₀_card ▸ hev'
        have hE₀_le : #E₀ ≤ L := hE₀_card ▸ hle'
        have hE₀_cov : IsEvenCover H E₀ := by
          intro v
          have hcard_v : #{c ∈ E₀ | v ∈ H.edges c} = #{i ∈ E' | v ∈ Hrem.edges i} := by
            have heq : (E₀.filter (fun c ↦ v ∈ H.edges c)) =
                (E'.filter (fun i ↦ v ∈ Hrem.edges i)).image (fun i ↦ (eRem i).1) := by
              ext c
              simp only [E₀, mem_filter, mem_image, Hrem]
              constructor
              · rintro ⟨⟨i, hi, rfl⟩, hv⟩; exact ⟨i, ⟨hi, hv⟩, rfl⟩
              · rintro ⟨i, ⟨hi, hv⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hv⟩
            rw [heq, card_image_of_injective _ hinj]
          rw [hcard_v]
          exact hcov' v
        -- Recurse on `rem \ E₀`
        have hrem'_card : #(rem \ E₀) ≤ N := by
          rw [card_sdiff_of_subset hE₀_sub]
          have : 1 ≤ #E₀ := hE₀_ne.card_pos
          omega
        obtain ⟨M', Erest, hbound', hsub', hne_r, hev_r, hle_r, hcov_r, hdisj_r⟩ :=
          ih (rem \ E₀) hrem'_card
        let E : Fin (M' + 1) → Finset (Fin m) := Fin.cases E₀ Erest
        refine ⟨M' + 1, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hcard_split : (#rem : ℝ) = (#(rem \ E₀) : ℝ) + (#E₀ : ℝ) := by
            have hnat : #rem = #(rem \ E₀) + #E₀ := by
              rw [card_sdiff_of_subset hE₀_sub]
              have := card_le_card hE₀_sub
              omega
            exact_mod_cast hnat
          have hE₀_leR : (#E₀ : ℝ) ≤ L := by exact_mod_cast hE₀_le
          push_cast
          linarith only [hcard_split, hbound', hE₀_leR]
        · intro j; refine Fin.cases hE₀_sub (fun j' ↦ (hsub' j').trans sdiff_subset) j
        · intro j; refine Fin.cases hE₀_ne hne_r j
        · intro j; refine Fin.cases hE₀_ev hev_r j
        · intro j; refine Fin.cases hE₀_le hle_r j
        · intro j; refine Fin.cases hE₀_cov hcov_r j
        · intro j₁ j₂
          refine Fin.cases ?_ ?_ j₁ <;> refine Fin.cases ?_ ?_ j₂
          · intro hne; exact absurd rfl hne
          · intro j₂' _
            exact disjoint_sdiff_self_right.mono_right (hsub' j₂')
          · intro j₁' _
            exact disjoint_sdiff_self_left.mono_left (hsub' j₁')
          · intro j₂' j₁' hne
            exact hdisj_r j₁' j₂' (fun h ↦ hne (congrArg Fin.succ h))
      · refine ⟨0, fun j ↦ Fin.elim0 j, ?_, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
          fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
          fun j ↦ Fin.elim0 j⟩
        push Not at hdense
        simp only [Nat.cast_zero, zero_mul]
        linarith only [hdense]
  obtain ⟨M, E, hbound, _, hne, hev, hle, hcov, hdisj⟩ := hrec m univ (by simp)
  refine ⟨M, E, ?_, hne, hev, hle, hcov, hdisj⟩
  have hL_posR : (0 : ℝ) < L := by exact_mod_cast hL_pos
  rw [div_le_iff₀ (by positivity)]
  simp only [card_univ, Fintype.card_fin] at hbound
  dsimp only [thresh] at hbound
  linarith only [hbound, hm_ge]

/-- Universal constant `c_weak = 32 * cRefute ^ k` for Theorem 12 (`main.tex:778`). -/
noncomputable def cWeak (k : ℕ) : ℝ := 32 * cRefute ^ k

/-- Explicit value of `cWeak`. -/
theorem cWeak_eq (k : ℕ) : cWeak k = 32 * cRefute ^ k := by rfl

/-- **Theorem 12 (`thm: weak_refutation`, `main.tex:773-782`, sharp repair)**:
For any `k ≥ 2`, `n ≥ 2`, `k ≤ r`, `8 * r ≤ n`, any `k`-uniform multi-hypergraph `H` with
`m ≥ cWeak k * n * (n / r) ^ (k / 2 - 1) * log n` edges, and any `γ`-biased distribution `D`
over `Fin m → Bool` (`0 ≤ γ`), letting `L := 4 * ⌈r * log n⌉₊`:
`Pr_{b ~ D}[H.xorVal b ≤ 1 - 1 / (8 * L)] ≥ 1 - 2 * γ - 4 * L / m`. -/
theorem thm_weak_refutation {k n m r : ℕ}
    (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hkr : k ≤ r) (hrn : 8 * r ≤ n)
    {γ : ℝ} (hγ : 0 ≤ γ) {D : PMF (Fin m → Bool)} (hD : IsSmallBias γ D)
    (H : UniformMultiHypergraph k n m)
    (hm_ge : cWeak k * (n : ℝ) * ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1) * Real.log n ≤ m) :
    let L := 4 * ⌈(r : ℝ) * Real.log n⌉₊
    1 - 2 * γ - 4 * (L : ℝ) / m ≤
      (D.toOuterMeasure {b | H.xorVal b ≤ 1 - 1 / (8 * (L : ℝ))}).toReal := by
  classical
  intro L
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hL_pos : 0 < L := by
    have : 0 < ⌈(r : ℝ) * Real.log n⌉₊ := Nat.ceil_pos.mpr (mul_pos hr_pos hlog_pos)
    dsimp only [L]; omega
  have hL_posR : (0 : ℝ) < L := by exact_mod_cast hL_pos
  have hm_ge' : 2 * (cRefute ^ k * 16 * (n : ℝ) * Real.log n *
      ((n : ℝ) / r) ^ ((k : ℝ) / 2 - 1)) ≤ m := by
    unfold cWeak at hm_ge; linarith only [hm_ge]
  have hm_pos : 0 < m := by
    have hc : 0 < cWeak k := by rw [cWeak, cRefute_eq]; positivity
    have hpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge
    exact_mod_cast hpos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  obtain ⟨M, E, hM_ge, hne, hev, hle, hcov, hdisj⟩ :=
    exists_disjoint_evenCovers hn hk2 hkr hrn H hm_ge'
  have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM_ge
  let Z (b : Fin m → Bool) : ℝ := ∑ j : Fin M, signVal (parityOn (E j) b)
  -- Second moment: `E[Z ^ 2] ≤ M + γ * M ^ 2`
  have hZ2_exp : (∑ b : Fin m → Bool, (D b).toReal * Z b ^ 2) ≤ (M : ℝ) + γ * (M : ℝ) ^ 2 := by
    have hZ2 : ∀ b : Fin m → Bool, Z b ^ 2 =
        ∑ j₁ : Fin M, ∑ j₂ : Fin M,
          signVal (parityOn (E j₁) b) * signVal (parityOn (E j₂) b) := by
      intro b; dsimp only [Z]; rw [sq, sum_mul_sum]
    simp_rw [hZ2, mul_sum]
    rw [sum_comm]
    have hswap : (∑ j₁ : Fin M, ∑ b : Fin m → Bool, ∑ j₂ : Fin M,
          (D b).toReal * (signVal (parityOn (E j₁) b) * signVal (parityOn (E j₂) b))) =
        ∑ j₁ : Fin M, ∑ j₂ : Fin M, ∑ b : Fin m → Bool,
          (D b).toReal * (signVal (parityOn (E j₁) b) * signVal (parityOn (E j₂) b)) :=
      sum_congr rfl fun j₁ _ ↦ sum_comm
    rw [hswap]
    have hpair : ∀ j₁ j₂ : Fin M,
        (∑ b : Fin m → Bool, (D b).toReal *
          (signVal (parityOn (E j₁) b) * signVal (parityOn (E j₂) b))) ≤
        if j₁ = j₂ then (1 : ℝ) else γ := by
      intro j₁ j₂
      by_cases heq : j₁ = j₂
      · subst heq
        rw [ite_eq_left rfl]
        have h1 : ∀ b, signVal (parityOn (E j₁) b) * signVal (parityOn (E j₁) b) = 1 := fun b ↦ by
          rw [signVal_mul_self]
        simp_rw [h1, mul_one, sum_toReal]
        exact le_rfl
      · rw [ite_eq_right heq]
        have hprod_chi : ∀ b, signVal (parityOn (E j₁) b) * signVal (parityOn (E j₂) b) =
            chi ℝ (E j₁ ∪ E j₂) b := fun b ↦ by
          rw [← chi_eq_signVal_parityOn, ← chi_eq_signVal_parityOn, chi_eq_prod_signVal,
            chi_eq_prod_signVal, chi_eq_prod_signVal, prod_union (hdisj j₁ j₂ heq)]
        simp_rw [hprod_chi]
        have hbias := hD (E j₁ ∪ E j₂) ((hne j₁).mono subset_union_left)
        exact (le_abs_self _).trans hbias
    calc ∑ j₁ : Fin M, ∑ j₂ : Fin M, _
        ≤ ∑ j₁ : Fin M, ∑ j₂ : Fin M, if j₁ = j₂ then (1 : ℝ) else γ :=
          sum_le_sum fun j₁ _ ↦ sum_le_sum fun j₂ _ ↦ hpair j₁ j₂
      _ ≤ ∑ j₁ : Fin M, ∑ j₂ : Fin M, ((if j₁ = j₂ then (1 : ℝ) else 0) + γ) := by
          refine sum_le_sum fun j₁ _ ↦ sum_le_sum fun j₂ _ ↦ ?_
          split_ifs <;> linarith only [hγ]
      _ = (M : ℝ) + γ * (M : ℝ) ^ 2 := by
          simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
          ring
  -- Whenever `Z b ^ 2 < M ^ 2 / 2`, at least `M / 8` covers have odd parity
  have hgood_sub : {b : Fin m → Bool | Z b ^ 2 < (M : ℝ) ^ 2 / 2} ⊆
      {b : Fin m → Bool | H.xorVal b ≤ 1 - 1 / (8 * (L : ℝ))} := by
    intro b hb
    have hZ2_lt : Z b ^ 2 < (M : ℝ) ^ 2 / 2 := Set.mem_ofPred_eq.mp hb
    have hZ_lt : Z b < (3 / 4 : ℝ) * M := by
      by_contra hge
      push Not at hge
      have hsq : ((3 / 4 : ℝ) * M) ^ 2 ≤ Z b ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge 2
      have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hM_pos
      nlinarith only [hZ2_lt, hsq, hM2_pos]
    let badJ : Finset (Fin M) := univ.filter (fun j ↦ parityOn (E j) b = true)
    have hZ_eq : Z b = (M : ℝ) - 2 * (#badJ : ℝ) := by
      have hterm : ∀ j : Fin M,
          signVal (parityOn (E j) b) =
            1 - 2 * (if parityOn (E j) b = true then (1 : ℝ) else 0) := by
        intro j; cases parityOn (E j) b <;> norm_num [signVal]
      dsimp only [Z]
      simp_rw [hterm]
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        ← mul_sum, sum_boole]
    have hbadJ_ge : (M : ℝ) / 8 < (#badJ : ℝ) := by linarith only [hZ_lt, hZ_eq]
    rw [Set.mem_ofPred_eq, UniformMultiHypergraph.xorVal_eq, WeightedKXORScheme.val_le_iff]
    intro x
    rw [WeightedKXORScheme.eval_eq_sum_div, abs_div, abs_of_pos hmR, div_le_iff₀ hmR]
    let U : Finset (Fin m) := univ.biUnion E
    have hsplit_sum :
        (∑ c : Fin m, H.toKXORScheme.weights c * signVal (b c) *
          chi ℝ (H.toKXORScheme.hypergraph.edges c) x) =
        (∑ j : Fin M, ∑ c ∈ E j, signVal (b c) * chi ℝ (H.edges c) x) +
          (∑ c ∈ univ \ U, signVal (b c) * chi ℝ (H.edges c) x) := by
      have hpart : (univ : Finset (Fin m)) = U ∪ (univ \ U) :=
        (union_sdiff_of_subset (subset_univ U)).symm
      have hdisjU : Disjoint U (univ \ U) := disjoint_sdiff_self_right
      have h1 : ∀ c, H.toKXORScheme.weights c * signVal (b c) *
          chi ℝ (H.toKXORScheme.hypergraph.edges c) x =
          signVal (b c) * chi ℝ (H.edges c) x := fun c ↦ by simp
      simp_rw [h1]
      conv_lhs => rw [hpart]
      rw [sum_union hdisjU, sum_biUnion (fun j₁ _ j₂ _ hne ↦ hdisj j₁ j₂ hne)]
    have hcard_part : (∑ j : Fin M, (#(E j) : ℝ)) + (#(univ \ U) : ℝ) = m := by
      have hnat : (∑ j : Fin M, #(E j)) + #(univ \ U) = m := by
        rw [← card_biUnion (fun j₁ _ j₂ _ hne ↦ hdisj j₁ j₂ hne)]
        have hsubU : U ⊆ univ := subset_univ _
        rw [card_sdiff_of_subset hsubU, Nat.add_sub_of_le (card_le_card hsubU)]
        simp
      exact_mod_cast hnat
    have hper_j : ∀ j : Fin M,
        |∑ c ∈ E j, signVal (b c) * chi ℝ (H.edges c) x| ≤
          (#(E j) : ℝ) - (if j ∈ badJ then 2 else 0) := by
      intro j
      by_cases hj : j ∈ badJ
      · rw [ite_eq_left hj]
        exact abs_sum_le_sub_two_of_even_size_evenCover (hcov j) (hev j)
          (mem_filter.mp hj).2 x
      · rw [ite_eq_right hj, sub_zero]
        calc |∑ c ∈ E j, signVal (b c) * chi ℝ (H.edges c) x|
            ≤ ∑ c ∈ E j, |signVal (b c) * chi ℝ (H.edges c) x| := abs_sum_le_sum_abs _ _
          _ = (#(E j) : ℝ) := by
              simp only [abs_mul, abs_signVal, abs_chi, mul_one, sum_const, nsmul_eq_mul]
    have hrem_abs : |∑ c ∈ univ \ U, signVal (b c) * chi ℝ (H.edges c) x| ≤ (#(univ \ U) : ℝ) := by
      calc |∑ c ∈ univ \ U, signVal (b c) * chi ℝ (H.edges c) x|
          ≤ ∑ c ∈ univ \ U, |signVal (b c) * chi ℝ (H.edges c) x| := abs_sum_le_sum_abs _ _
        _ = (#(univ \ U) : ℝ) := by
            simp only [abs_mul, abs_signVal, abs_chi, mul_one, sum_const, nsmul_eq_mul]
    have habs_le : |∑ c : Fin m, H.toKXORScheme.weights c * signVal (b c) *
        chi ℝ (H.toKXORScheme.hypergraph.edges c) x| ≤ (m : ℝ) - 2 * (#badJ : ℝ) := by
      rw [hsplit_sum]
      calc |(∑ j : Fin M, ∑ c ∈ E j, signVal (b c) * chi ℝ (H.edges c) x) +
              ∑ c ∈ univ \ U, signVal (b c) * chi ℝ (H.edges c) x|
          ≤ |∑ j : Fin M, ∑ c ∈ E j, signVal (b c) * chi ℝ (H.edges c) x| +
              |∑ c ∈ univ \ U, signVal (b c) * chi ℝ (H.edges c) x| := abs_add_le _ _
        _ ≤ (∑ j : Fin M, |∑ c ∈ E j, signVal (b c) * chi ℝ (H.edges c) x|) +
              (#(univ \ U) : ℝ) := add_le_add (abs_sum_le_sum_abs _ _) hrem_abs
        _ ≤ (∑ j : Fin M, ((#(E j) : ℝ) - (if j ∈ badJ then 2 else 0))) +
              (#(univ \ U) : ℝ) := by gcongr with j; exact hper_j j
        _ = ((∑ j : Fin M, (#(E j) : ℝ)) + (#(univ \ U) : ℝ)) -
              ∑ j : Fin M, (if j ∈ badJ then (2 : ℝ) else 0) := by
              rw [sum_sub_distrib]; ring
        _ = (m : ℝ) - 2 * (#badJ : ℝ) := by
              rw [hcard_part, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; ring
    have hcancel_ge : (m : ℝ) / (8 * (L : ℝ)) ≤ 2 * (#badJ : ℝ) := by
      have h1 : (m : ℝ) / (16 * (L : ℝ)) ≤ (M : ℝ) / 8 := by
        have := div_le_div_of_nonneg_right hM_ge (by norm_num : (0 : ℝ) ≤ 8)
        calc (m : ℝ) / (16 * (L : ℝ)) = (m : ℝ) / (2 * (L : ℝ)) / 8 := by ring
          _ ≤ (M : ℝ) / 8 := this
      have h2 : (m : ℝ) / (8 * (L : ℝ)) = 2 * ((m : ℝ) / (16 * (L : ℝ))) := by ring
      linarith only [h1, h2, hbadJ_ge]
    calc |∑ c : Fin m, H.toKXORScheme.weights c * signVal (b c) *
          chi ℝ (H.toKXORScheme.hypergraph.edges c) x|
        ≤ (m : ℝ) - 2 * (#badJ : ℝ) := habs_le
      _ ≤ (m : ℝ) - (m : ℝ) / (8 * (L : ℝ)) := by linarith only [hcancel_ge]
      _ = (1 - 1 / (8 * (L : ℝ))) * m := by ring
  -- Apply Markov on `Z ^ 2` at threshold `M ^ 2 / 2`
  have hmarkov := pmf_prob_ge_le_expect_div D (X := fun b ↦ Z b ^ 2) (t := (M : ℝ) ^ 2 / 2)
    (fun b ↦ sq_nonneg _) (by positivity)
  have hfail_le : (D.toOuterMeasure {b : Fin m → Bool | (M : ℝ) ^ 2 / 2 ≤ Z b ^ 2}).toReal ≤
      2 * γ + 4 * (L : ℝ) / m := by
    have hinv_M : 2 / (M : ℝ) ≤ 4 * (L : ℝ) / m := by
      rw [div_le_div_iff₀ hM_pos hmR]
      have h1 := (div_le_iff₀ (show (0 : ℝ) < 2 * (L : ℝ) by positivity)).mp hM_ge
      linarith only [h1]
    calc (D.toOuterMeasure {b | (M : ℝ) ^ 2 / 2 ≤ Z b ^ 2}).toReal
        ≤ ((M : ℝ) + γ * (M : ℝ) ^ 2) / ((M : ℝ) ^ 2 / 2) :=
          hmarkov.trans (div_le_div_of_nonneg_right hZ2_exp (by positivity))
      _ = 2 * γ + 2 / (M : ℝ) := by field_simp; ring
      _ ≤ 2 * γ + 4 * (L : ℝ) / m := by linarith only [hinv_M]
  have hcomp := toOuterMeasure_toReal_add_compl D {b : Fin m → Bool | Z b ^ 2 < (M : ℝ) ^ 2 / 2}
  have hcompl_eq : {b : Fin m → Bool | Z b ^ 2 < (M : ℝ) ^ 2 / 2}ᶜ =
      {b : Fin m → Bool | (M : ℝ) ^ 2 / 2 ≤ Z b ^ 2} := by
    ext b; simp [not_lt]
  rw [hcompl_eq] at hcomp
  have hmono : (D.toOuterMeasure {b : Fin m → Bool | Z b ^ 2 < (M : ℝ) ^ 2 / 2}).toReal ≤
      (D.toOuterMeasure {b : Fin m → Bool | H.xorVal b ≤ 1 - 1 / (8 * (L : ℝ))}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hgood_sub)
  linarith only [hcomp, hfail_le, hmono]

/-- **Case-1 Sharpness Counterexample for Theorem 12 (`main.tex:780`) at `γ = 0`**:
For EVERY `k`-uniform multi-hypergraph `H` (`m ≥ 1`), under the uniform distribution `D`
(which is `0`-biased, `γ = 0`), the all-`false` string `b₀` satisfies `H.xorVal b₀ = 1` with
probability `2 ^ (-m) > 0`. Hence for EVERY `δ > 0`,
`Pr_{b ~ D}[H.xorVal b ≤ 1 - δ] ≤ 1 - 2 ^ (-m) < 1 = 1 - 2 * 0`,
proving that an additive `O(r log n / m)` (or `2 ^ (-m)`) failure term is mathematically
necessary in `main.tex:780`. -/
theorem thm_weak_refutation_counterexample {k n m : ℕ} (hm : 0 < m)
    (H : UniformMultiHypergraph k n m) {δ : ℝ} (hδ : 0 < δ) :
    let D := uniformOfFintype (Fin m → Bool)
    IsSmallBias 0 D ∧
      (D.toOuterMeasure {b | H.xorVal b ≤ 1 - δ}).toReal ≤ 1 - ((2 : ℝ) ^ m)⁻¹ ∧
      (D.toOuterMeasure {b | H.xorVal b ≤ 1 - δ}).toReal < 1 - 2 * (0 : ℝ) := by
  intro D
  have hle : (D.toOuterMeasure {b | H.xorVal b ≤ 1 - δ}).toReal ≤ 1 - ((2 : ℝ) ^ m)⁻¹ := by
    let b₀ : Fin m → Bool := fun _ ↦ false
    have hval1 : H.xorVal b₀ = 1 := by
      rw [UniformMultiHypergraph.xorVal_eq]
      apply le_antisymm (H.toKXORScheme.val_le_one b₀)
      have hev : H.toKXORScheme.eval b₀ (fun _ ↦ false) = 1 := by
        rw [WeightedKXORScheme.eval_eq_sum_div]
        have hterm : ∀ c : Fin m,
            H.toKXORScheme.weights c * signVal (b₀ c) *
              chi ℝ (H.toKXORScheme.hypergraph.edges c) (fun _ ↦ false) = 1 := fun c ↦ by
          simp [b₀, chi_eq_prod_signVal]
        simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact div_self (by exact_mod_cast hm.ne')
      have h1 := H.toKXORScheme.abs_eval_le_val b₀ (fun _ ↦ false)
      rwa [hev, abs_one] at h1
    have hsub : {b₀} ⊆ {b : Fin m → Bool | H.xorVal b ≤ 1 - δ}ᶜ := by
      intro b hb
      rw [Set.mem_singleton_iff.mp hb, Set.mem_compl_iff, Set.mem_ofPred_eq, hval1]
      linarith only [hδ]
    have hcomp := toOuterMeasure_toReal_add_compl D {b : Fin m → Bool | H.xorVal b ≤ 1 - δ}
    have hmono : (D.toOuterMeasure {b₀}).toReal ≤
        (D.toOuterMeasure {b : Fin m → Bool | H.xorVal b ≤ 1 - δ}ᶜ).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hsub)
    have hsing : (D.toOuterMeasure {b₀}).toReal = ((2 : ℝ) ^ m)⁻¹ := by
      rw [PMF.toOuterMeasure_apply_singleton]
      simp [D, uniformOfFintype_apply]
    linarith only [hcomp, hmono, hsing]
  refine ⟨fun S hS ↦ by simpa using isKWiseSmallBias_uniform m #S S hS le_rfl, hle, ?_⟩
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := by positivity
  linarith only [hle, hpos]

end Papers.arxiv_2507_22265
