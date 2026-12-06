module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apurba Sarkar, Kalyan Hansda, Makhan Maji,
   "Linear Codes Derived from the Structure of Unit Graphs Over $\mathbb{Z}_n$",
   arXiv:2503.03421 (v1), https://arxiv.org/abs/2503.03421. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.UnitGraph
public import PaperLib.InformationTheory.Coding.GraphIncidence
public import PaperLib.InformationTheory.Coding.SpherePacking

import Papers.arxiv_2503_03421.Structure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Linear Codes from Unit Graphs Over Odd Prime-Power Products

This module formalizes Theorem 2.6, Corollary 2.7, and the small-order boundary analysis at
$n = 3$ from Sarkar, Hansda, and Maji, *"Linear Codes Derived from the Structure of Unit Graphs
Over $\mathbb{Z}_n$"* (`arXiv:2503.03421v1`):

1. **Primal binary incidence code (`Theorem 2.6`, first part)**: for distinct odd primes
   $p_1, \dots, p_r$ ($r \ge 1$) and exponents $n_1, \dots, n_r \ge 1$, setting
   $N = \prod_i p_i^{n_i}$ and $\Phi = \prod_i \phi(p_i^{n_i})$, the binary linear code generated
   by the $|V| \times |E|$ incidence matrix of $G(\mathbb{Z}_{p_1^{n_1}} \oplus \cdots \oplus
   \mathbb{Z}_{p_r^{n_r}})$ has parameters
   $[\frac{1}{2}(N - 1)\Phi,\, N - 1,\, \Phi - 1]_2$.
2. **Dual binary incidence code (`Theorem 2.6`, second part) and `Corollary 2.7`**: for all
   $N > 3$, the unit graph has girth $3$ and the Euclidean dual code has parameters
   $[\frac{1}{2}(N - 1)\Phi,\, \frac{1}{2}(N - 1)(\Phi - 2),\, 3]_2$, giving $2$-error detection
   and $1$-error correction.
3. **Small-order counterexample at $N = 3$ ($r = 1, p_1 = 3, n_1 = 1$)**: $G(\mathbb{Z}_3) \cong
   P_3$ is acyclic of girth $0$, so its binary dual incidence code is trivial (`⊥`) with
   dimension $0$ and minimum Hamming distance $0 \ne 3$.

## Main results

* `Papers.arxiv_2503_03421.card_edgeSet_unitGraph_pi_odd_prime_pow`
* `Papers.arxiv_2503_03421.finrank_binaryCode_unitGraph_pi_odd_prime_pow`
* `Papers.arxiv_2503_03421.hammingMinDist_binaryCode_unitGraph_pi_odd_prime_pow`
* `Papers.arxiv_2503_03421.finrank_dualBinaryCode_unitGraph_pi_odd_prime_pow`
* `Papers.arxiv_2503_03421.girth_unitGraph_pi_odd_prime_pow`
* `Papers.arxiv_2503_03421.hammingMinDist_dualBinaryCode_unitGraph_pi_odd_prime_pow`
* `Papers.arxiv_2503_03421.dualBinaryCode_error_detection_and_correction`
* `Papers.arxiv_2503_03421.finrank_dualBinaryCode_unitGraph_zmod_three`
* `Papers.arxiv_2503_03421.hammingMinDist_dualBinaryCode_unitGraph_zmod_three`

## Source correspondence

`Apurba_1.tex` (Section 2):
* Theorem 2.6:
  `card_edgeSet_unitGraph_pi_odd_prime_pow`,
  `finrank_binaryCode_unitGraph_pi_odd_prime_pow`,
  `hammingMinDist_binaryCode_unitGraph_pi_odd_prime_pow`,
  `finrank_dualBinaryCode_unitGraph_pi_odd_prime_pow`,
  `girth_unitGraph_pi_odd_prime_pow`,
  `hammingMinDist_dualBinaryCode_unitGraph_pi_odd_prime_pow`.
* Corollary 2.7:
  `dualBinaryCode_error_detection_and_correction`.
* Counterexample for $N = 3$ ($G(\mathbb{Z}_3)$):
  `finrank_dualBinaryCode_unitGraph_zmod_three`,
  `hammingMinDist_dualBinaryCode_unitGraph_zmod_three`.
-/

public section

namespace Papers.arxiv_2503_03421

open SimpleGraph

section BinaryIncidenceCodes

private lemma isUnit_pi_iff' {ι : Type*} {α : ι → Type*} [∀ i, Monoid (α i)]
    {x : ∀ i, α i} : IsUnit x ↔ ∀ i, IsUnit (x i) := by
  refine ⟨fun ⟨u, hu⟩ i ↦ ?_, fun h ↦ ?_⟩
  · exact ⟨⟨u.1 i, u⁻¹.1 i, congrFun u.mul_inv i, congrFun u.inv_mul i⟩, congrFun hu i⟩
  · refine ⟨⟨fun i ↦ (h i).unit.1, fun i ↦ (h i).unit⁻¹.1,
      funext fun i ↦ (h i).unit.mul_inv, funext fun i ↦ (h i).unit.inv_mul⟩,
      funext fun i ↦ (h i).unit_spec⟩

private lemma nontrivial_pi_odd_prime_pow' {r : ℕ} {p n : Fin r → ℕ} (hr : 1 ≤ r)
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) :
    Nontrivial (∀ i, ZMod (p i ^ n i)) := by
  let i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
  have hgt1 : 1 < p i₀ ^ n i₀ :=
    Nat.one_lt_pow (Nat.ne_of_gt (hn i₀)) (hp i₀).1.one_lt
  have : NeZero (p i₀ ^ n i₀) := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hgt1)⟩
  have : Nontrivial (ZMod (p i₀ ^ n i₀)) := ZMod.nontrivial_iff.mpr (Nat.ne_of_gt hgt1)
  refine ⟨⟨fun _ ↦ 0, fun i ↦ if i = i₀ then 1 else 0, fun h ↦ ?_⟩⟩
  have h0 := congrFun h i₀
  simp only [↓reduceIte] at h0
  exact zero_ne_one h0

private lemma two_le_totient_odd_prime_pow {p n : ℕ} (hp : p.Prime) (hodd : Odd p) (hn : 1 ≤ n) :
    2 ≤ (p ^ n).totient := by
  rw [Nat.totient_prime_pow hp (by omega)]
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  have hpow : 1 ≤ p ^ (n - 1) := Nat.one_le_pow (n - 1) p hp.pos
  have hmul : 1 * 2 ≤ p ^ (n - 1) * (p - 1) := Nat.mul_le_mul hpow (by omega)
  omega

private lemma two_le_prod_totient_odd_prime_pow {r : ℕ} {p n : Fin r → ℕ} (hr : 1 ≤ r)
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) :
    2 ≤ ∏ i, (p i ^ n i).totient := by
  let i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
  have h0 : 2 ≤ (p i₀ ^ n i₀).totient :=
    two_le_totient_odd_prime_pow (hp i₀).1 (hp i₀).2 (hn i₀)
  have hpos : ∀ i ∈ Finset.univ, 1 ≤ (p i ^ n i).totient := fun i _ ↦
    Nat.totient_pos.mpr (Nat.one_le_pow (n i) (p i) (hp i).1.pos)
  have hdvd : (p i₀ ^ n i₀).totient ∣ ∏ i, (p i ^ n i).totient :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)
  have hprod_pos : 0 < ∏ i, (p i ^ n i).totient :=
    Finset.prod_pos fun i hi ↦ hpos i hi
  exact le_trans h0 (Nat.le_of_dvd hprod_pos hdvd)

private lemma minDegree_congr_inst' {V : Type*} (G : SimpleGraph V) [Nonempty V]
    (instF1 instF2 : Fintype V) (instD1 instD2 : DecidableRel G.Adj) :
    @SimpleGraph.minDegree V G instF1 instD1 = @SimpleGraph.minDegree V G instF2 instD2 := by
  let f1 (v : V) : Fintype (G.neighborSet v) :=
    @Subtype.fintype V (· ∈ G.neighborSet v) (instD1 v) instF1
  let f2 (v : V) : Fintype (G.neighborSet v) :=
    @Subtype.fintype V (· ∈ G.neighborSet v) (instD2 v) instF2
  have hdeg : ∀ v : V,
      @SimpleGraph.degree V G v (f1 v) = @SimpleGraph.degree V G v (f2 v) := by
    intro v
    rw [← @SimpleGraph.card_neighborFinset_eq_degree V G v (f1 v),
      ← @SimpleGraph.card_neighborFinset_eq_degree V G v (f2 v)]
    refine Finset.card_bij
      (s := @SimpleGraph.neighborFinset V G v (f1 v))
      (t := @SimpleGraph.neighborFinset V G v (f2 v))
      (fun w _ ↦ w)
      (fun w hw ↦ (@SimpleGraph.mem_neighborFinset V G v (f2 v) w).mpr
        ((@SimpleGraph.mem_neighborFinset V G v (f1 v) w).mp hw))
      (fun _ _ _ _ h ↦ h)
      (fun w hw ↦ ⟨w, (@SimpleGraph.mem_neighborFinset V G v (f1 v) w).mpr
        ((@SimpleGraph.mem_neighborFinset V G v (f2 v) w).mp hw), rfl⟩)
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := @SimpleGraph.exists_minimal_degree_vertex V G instF2 instD2 _
    have hle := @SimpleGraph.minDegree_le_degree V G instF1 instD1 v
    rw [hv]
    exact hle.trans_eq (hdeg v)
  · obtain ⟨v, hv⟩ := @SimpleGraph.exists_minimal_degree_vertex V G instF1 instD1 _
    have hle := @SimpleGraph.minDegree_le_degree V G instF2 instD2 v
    rw [hv]
    exact hle.trans_eq (hdeg v).symm

/-- Code length `|E(G)|` of the incidence code of `unitGraph (∀ i, ZMod (p i ^ n i))` for odd
primes `p_1, …, p_r`. -/
theorem card_edgeSet_unitGraph_pi_odd_prime_pow {r : ℕ} {p n : Fin r → ℕ}
    [∀ i, NeZero (p i ^ n i)]
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) :
    Fintype.card (unitGraph (∀ i, ZMod (p i ^ n i))).edgeSet =
      ((∏ i, p i ^ n i) - 1) * (∏ i, (p i ^ n i).totient) / 2 := by
  have hodd : ∀ i, Odd (p i ^ n i) := fun i ↦ (hp i).2.pow
  rw [← SimpleGraph.edgeFinset_card, card_edgeFinset_unitGraph_pi_zmod_of_all_odd hodd]

/-- Dimension of the binary primal incidence code of `unitGraph (∀ i, ZMod (p i ^ n i))` for odd
primes `p_1, …, p_r` (`r ≥ 1`) and positive exponents `n_1, …, n_r`. -/
theorem finrank_binaryCode_unitGraph_pi_odd_prime_pow {r : ℕ} {p n : Fin r → ℕ}
    [∀ i, NeZero (p i ^ n i)] (hr : 1 ≤ r)
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) :
    Module.finrank (ZMod 2)
        ((unitGraph (∀ i, ZMod (p i ^ n i))).incidenceCode (ZMod 2)) =
      (∏ i, p i ^ n i) - 1 := by
  rw [finrank_incidenceCode_of_char_two _ (connected_unitGraph_pi_odd_prime_pow hr hp hn) (ZMod 2),
    Fintype.card_pi]
  simp [ZMod.card]

/-- Minimum Hamming distance of the binary primal incidence code of
`unitGraph (∀ i, ZMod (p i ^ n i))` for odd primes `p_1, …, p_r` (`r ≥ 1`) and positive exponents
`n_1, …, n_r`. -/
theorem hammingMinDist_binaryCode_unitGraph_pi_odd_prime_pow {r : ℕ} {p n : Fin r → ℕ}
    [∀ i, NeZero (p i ^ n i)] (hr : 1 ≤ r)
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) :
    Set.hammingMinDist
        (((unitGraph (∀ i, ZMod (p i ^ n i))).incidenceCode (ZMod 2) :
            TauCeti.LinearCode (ZMod 2) (unitGraph (∀ i, ZMod (p i ^ n i))).edgeFinset) :
          Set ((unitGraph (∀ i, ZMod (p i ^ n i))).edgeFinset → ZMod 2)) =
      (∏ i, (p i ^ n i).totient) - 1 := by
  have : Nontrivial (∀ i, ZMod (p i ^ n i)) := nontrivial_pi_odd_prime_pow' hr hp hn
  rw [hammingMinDist_incidenceCode_eq_toNat_of_char_two _
      (connected_unitGraph_pi_odd_prime_pow hr hp hn) (ZMod 2),
    edgeConnectivity_toNat_unitGraph_pi_odd_prime_pow hr hp hn]

/-- Dimension of the binary Euclidean dual incidence code of
`unitGraph (∀ i, ZMod (p i ^ n i))` for odd primes `p_1, …, p_r` (`r ≥ 1`) and positive exponents
`n_1, …, n_r`. -/
theorem finrank_dualBinaryCode_unitGraph_pi_odd_prime_pow {r : ℕ} {p n : Fin r → ℕ}
    [∀ i, NeZero (p i ^ n i)] (hr : 1 ≤ r)
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hn : ∀ i, 1 ≤ n i) :
    Module.finrank (ZMod 2)
        ((unitGraph (∀ i, ZMod (p i ^ n i))).incidenceCode (ZMod 2)).euclideanDual =
      ((∏ i, p i ^ n i) - 1) * ((∏ i, (p i ^ n i).totient) - 2) / 2 := by
  have hconn := connected_unitGraph_pi_odd_prime_pow hr hp hn
  rw [finrank_euclideanDual_incidenceCode_of_char_two _ hconn (ZMod 2),
    card_edgeFinset_unitGraph_pi_zmod_of_all_odd fun i ↦ (hp i).2.pow, Fintype.card_pi]
  have hcard : ∏ i, Fintype.card (ZMod (p i ^ n i)) = ∏ i, p i ^ n i :=
    Finset.prod_congr rfl fun i _ ↦ ZMod.card (p i ^ n i)
  rw [hcard]
  set N : ℕ := ∏ i, p i ^ n i
  set Φ : ℕ := ∏ i, (p i ^ n i).totient
  have hΦ2 : 2 ≤ Φ := two_le_prod_totient_odd_prime_pow hr hp hn
  have h1leN : 1 ≤ N := Finset.one_le_prod fun i _ ↦ Nat.one_le_pow (n i) (p i) (hp i).1.pos
  have h2_mul :
      2 * ((N - 1) * Φ / 2 - (N - 1)) = (N - 1) * (Φ - 2) := by
    have hev : Even ((N - 1) * Φ) := by
      have h2_eq : 2 * (unitGraph (∀ i, ZMod (p i ^ n i))).edgeFinset.card = (N - 1) * Φ :=
        two_mul_card_edgeFinset_unitGraph_pi_zmod_of_all_odd fun i ↦ (hp i).2.pow
      exact ⟨(unitGraph (∀ i, ZMod (p i ^ n i))).edgeFinset.card, by omega⟩
    have hdiv2 : 2 * ((N - 1) * Φ / 2) = (N - 1) * Φ := Nat.two_mul_div_two_of_even hev
    have hsub : (N - 1) * Φ = (N - 1) * (Φ - 2) + 2 * (N - 1) := by
      calc
        (N - 1) * Φ = (N - 1) * ((Φ - 2) + 2) := by rw [Nat.sub_add_cancel hΦ2]
        _ = (N - 1) * (Φ - 2) + 2 * (N - 1) := by ring
    omega
  omega

private lemma isUnit_natCast_zmod_prime_pow {p n k : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hndvd : ¬ p ∣ k) : IsUnit (k : ZMod (p ^ n)) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hn).mpr hndvd

private lemma natCast_zmod_ne_of_lt {m a b : ℕ} (hab : a < b) (hbm : b < m) :
    (a : ZMod m) ≠ (b : ZMod m) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (lt_trans hab hbm), ZMod.val_natCast_of_lt hbm] at hv
  omega

private lemma girth_eq_three_of_triangle {V : Type*} (G : SimpleGraph V)
    {v₀ v₁ v₂ : V} (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂)
    (h20 : G.Adj v₂ v₀) : G.girth = 3 := by
  let w : G.Walk v₀ v₀ := Walk.cons h01 (Walk.cons h12 h20.toWalk)
  have hw_cyc : w.IsCycle :=
    ⟨⟨by simp [w, h01.ne, h01.ne', h12.ne, h20.ne, h20.ne'], by simp [w]⟩,
      by simp [w, h01.ne', h12.ne, h20.ne]⟩
  have hle : G.girth ≤ 3 := hw_cyc.girth_le_length
  have hge : 3 ≤ G.girth := three_le_girth fun hacyc ↦ hacyc w hw_cyc
  omega

/-- Girth of `unitGraph (∀ i, ZMod (p i ^ n i))` equals `3` whenever `∏ i, p i ^ n i > 3`. -/
theorem girth_unitGraph_pi_odd_prime_pow {r : ℕ} {p n : Fin r → ℕ}
    [∀ i, NeZero (p i ^ n i)]
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (hn : ∀ i, 1 ≤ n i) (hgt3 : 3 < ∏ i, p i ^ n i) :
    (unitGraph (∀ i, ZMod (p i ^ n i))).girth = 3 := by
  classical
  by_cases hge5 : ∃ i₀ : Fin r, 5 ≤ p i₀
  · obtain ⟨i₀, hi₀⟩ := hge5
    let v₀ : ∀ i, ZMod (p i ^ n i) := fun i ↦ if i = i₀ then (0 : ℕ) else (1 : ℕ)
    let v₁ : ∀ i, ZMod (p i ^ n i) := fun _ ↦ (1 : ℕ)
    let v₂ : ∀ i, ZMod (p i ^ n i) := fun i ↦ if i = i₀ then (2 : ℕ) else (1 : ℕ)
    have h2_unit : ∀ i, IsUnit (2 : ZMod (p i ^ n i)) := fun i ↦ by
      have hcast : (2 : ZMod (p i ^ n i)) = ((2 : ℕ) : ZMod (p i ^ n i)) := Nat.cast_ofNat
      rw [hcast]
      exact isUnit_natCast_zmod_prime_pow (hp i).1 (hn i) fun h2 ↦ by
        have := Nat.le_of_dvd (by decide) h2
        have := (hp i).1.two_le
        rcases (hp i).2 with ⟨k, hk⟩
        omega
    have hgt5_pow : 5 ≤ p i₀ ^ n i₀ :=
      le_trans hi₀ (Nat.le_self_pow (Nat.ne_of_gt (hn i₀)) (p i₀))
    have h01 : (unitGraph (∀ i, ZMod (p i ^ n i))).Adj v₀ v₁ := by
      refine ⟨fun h ↦ ?_, ?_⟩
      · have h0 := congrFun h i₀
        simp only [v₀, v₁, ↓reduceIte] at h0
        exact natCast_zmod_ne_of_lt (by omega) (by omega) h0
      · rw [isUnit_pi_iff']
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [Pi.add_apply, v₀, v₁, ↓reduceIte, Nat.cast_zero, Nat.cast_one, zero_add]
          exact isUnit_one
        · simp only [Pi.add_apply, v₀, v₁, hi, ↓reduceIte, Nat.cast_one, one_add_one_eq_two]
          exact h2_unit i
    have h12 : (unitGraph (∀ i, ZMod (p i ^ n i))).Adj v₁ v₂ := by
      refine ⟨fun h ↦ ?_, ?_⟩
      · have h0 := congrFun h i₀
        simp only [v₁, v₂, ↓reduceIte] at h0
        exact natCast_zmod_ne_of_lt (by omega) (by omega) h0
      · rw [isUnit_pi_iff']
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [Pi.add_apply, v₁, v₂, ↓reduceIte]
          have hsum : ((1 : ℕ) : ZMod (p i ^ n i)) + ((2 : ℕ) : ZMod (p i ^ n i)) =
              ((3 : ℕ) : ZMod (p i ^ n i)) := by norm_num
          rw [hsum]
          exact isUnit_natCast_zmod_prime_pow (hp i).1 (hn i) fun h3 ↦ by
            have := Nat.le_of_dvd (by decide) h3
            omega
        · simp only [Pi.add_apply, v₁, v₂, hi, ↓reduceIte, Nat.cast_one, one_add_one_eq_two]
          exact h2_unit i
    have h20 : (unitGraph (∀ i, ZMod (p i ^ n i))).Adj v₂ v₀ := by
      refine ⟨fun h ↦ ?_, ?_⟩
      · have h0 := congrFun h i₀
        simp only [v₂, v₀, ↓reduceIte] at h0
        exact natCast_zmod_ne_of_lt (by omega) (by omega) h0.symm
      · rw [isUnit_pi_iff']
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [Pi.add_apply, v₂, v₀, ↓reduceIte, Nat.cast_zero, add_zero]
          have hcast : ((2 : ℕ) : ZMod (p i ^ n i)) = (2 : ZMod (p i ^ n i)) := Nat.cast_ofNat
          rw [hcast]
          exact h2_unit i
        · simp only [Pi.add_apply, v₂, v₀, hi, ↓reduceIte, Nat.cast_one, one_add_one_eq_two]
          exact h2_unit i
    exact girth_eq_three_of_triangle _ h01 h12 h20
  · push Not at hge5
    have hp3 : ∀ i, p i = 3 := fun i ↦ by
      have hp2 := (hp i).1.two_le
      have hlt5 := hge5 i
      rcases (hp i).2 with ⟨k, hk⟩
      omega
    have hr1 : r = 1 := by
      by_contra hne1
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by subst hr0; simp at hgt3
      have hr2 : 2 ≤ r := by omega
      have hne : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp
      exact hpair hne ((hp3 _).trans (hp3 _).symm)
    subst hr1
    let i₀ : Fin 1 := 0
    have hprod_eq : ∏ i : Fin 1, p i ^ n i = 3 ^ n i₀ := by
      simp [hp3 i₀, i₀]
    rw [hprod_eq] at hgt3
    have hn2 : 2 ≤ n i₀ := by
      by_contra hlt2
      have hn1 : n i₀ = 1 := by have := hn i₀; omega
      rw [hn1, pow_one] at hgt3
      omega
    have h9 : 9 ≤ p i₀ ^ n i₀ := by
      rw [hp3 i₀]
      calc
        9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ n i₀ := Nat.pow_le_pow_right (by decide) hn2
    let v₀ : ∀ i : Fin 1, ZMod (p i ^ n i) := fun _ ↦ (1 : ℕ)
    let v₁ : ∀ i : Fin 1, ZMod (p i ^ n i) := fun _ ↦ (4 : ℕ)
    let v₂ : ∀ i : Fin 1, ZMod (p i ^ n i) := fun _ ↦ (7 : ℕ)
    have h01 : (unitGraph (∀ i : Fin 1, ZMod (p i ^ n i))).Adj v₀ v₁ := by
      refine ⟨fun h ↦ ?_, ?_⟩
      · exact natCast_zmod_ne_of_lt (by omega) (by omega) (congrFun h i₀)
      · rw [isUnit_pi_iff']
        intro i
        have hsum : (v₀ + v₁) i = ((5 : ℕ) : ZMod (p i ^ n i)) := by
          simp only [Pi.add_apply, v₀, v₁]
          norm_num
        rw [hsum]
        exact isUnit_natCast_zmod_prime_pow (hp i).1 (hn i) (by rw [hp3 i]; decide)
    have h12 : (unitGraph (∀ i : Fin 1, ZMod (p i ^ n i))).Adj v₁ v₂ := by
      refine ⟨fun h ↦ ?_, ?_⟩
      · exact natCast_zmod_ne_of_lt (by omega) (by omega) (congrFun h i₀)
      · rw [isUnit_pi_iff']
        intro i
        have hsum : (v₁ + v₂) i = ((11 : ℕ) : ZMod (p i ^ n i)) := by
          simp only [Pi.add_apply, v₁, v₂]
          norm_num
        rw [hsum]
        exact isUnit_natCast_zmod_prime_pow (hp i).1 (hn i) (by rw [hp3 i]; decide)
    have h20 : (unitGraph (∀ i : Fin 1, ZMod (p i ^ n i))).Adj v₂ v₀ := by
      refine ⟨fun h ↦ ?_, ?_⟩
      · exact natCast_zmod_ne_of_lt (by omega) (by omega) (congrFun h i₀).symm
      · rw [isUnit_pi_iff']
        intro i
        have hsum : (v₂ + v₀) i = ((8 : ℕ) : ZMod (p i ^ n i)) := by
          simp only [Pi.add_apply, v₂, v₀]
          norm_num
        rw [hsum]
        exact isUnit_natCast_zmod_prime_pow (hp i).1 (hn i) (by rw [hp3 i]; decide)
    exact girth_eq_three_of_triangle _ h01 h12 h20

/-- Minimum Hamming distance of the binary Euclidean dual incidence code of
`unitGraph (∀ i, ZMod (p i ^ n i))` equals `3` whenever `∏ i, p i ^ n i > 3`. -/
theorem hammingMinDist_dualBinaryCode_unitGraph_pi_odd_prime_pow {r : ℕ} {p n : Fin r → ℕ}
    [∀ i, NeZero (p i ^ n i)]
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (hn : ∀ i, 1 ≤ n i) (hgt3 : 3 < ∏ i, p i ^ n i) :
    Set.hammingMinDist
        (((unitGraph (∀ i, ZMod (p i ^ n i))).incidenceCode (ZMod 2)).euclideanDual :
          Set ((unitGraph (∀ i, ZMod (p i ^ n i))).edgeFinset → ZMod 2)) =
      3 := by
  have hg := girth_unitGraph_pi_odd_prime_pow hp hpair hn hgt3
  have hcyc : ¬ (unitGraph (∀ i, ZMod (p i ^ n i))).IsAcyclic := by
    intro hacyc
    rw [hacyc.girth_eq_zero] at hg
    omega
  rw [hammingMinDist_euclideanDual_incidenceCode_eq_girth _ (ZMod 2) hcyc (Or.inl inferInstance),
    hg]

/-- Error-detection and error-correction capabilities (Corollary 2.7) of the binary Euclidean
dual incidence code of `unitGraph (∀ i, ZMod (p i ^ n i))` for `∏ i, p i ^ n i > 3`: it detects
up to `2` errors and uniquely corrects any `1` error. -/
theorem dualBinaryCode_error_detection_and_correction {r : ℕ} {p n : Fin r → ℕ}
    [∀ i, NeZero (p i ^ n i)]
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (hn : ∀ i, 1 ≤ n i) (hgt3 : 3 < ∏ i, p i ^ n i) :
    let G := unitGraph (∀ i, ZMod (p i ^ n i))
    let C : Set (G.edgeFinset → ZMod 2) :=
      ((G.incidenceCode (ZMod 2)).euclideanDual : Set (G.edgeFinset → ZMod 2))
    (∀ {c y : G.edgeFinset → ZMod 2}, c ∈ C → y ≠ c → hammingDist c y ≤ 2 → y ∉ C) ∧
    (∀ {c₁ c₂ y : G.edgeFinset → ZMod 2},
      c₁ ∈ C → c₂ ∈ C → y ∈ TauCeti.hammingBall c₁ 1 → y ∈ TauCeti.hammingBall c₂ 1 → c₁ = c₂) := by
  intro G C
  have hd : Set.hammingMinDist C = 3 :=
    hammingMinDist_dualBinaryCode_unitGraph_pi_odd_prime_pow hp hpair hn hgt3
  refine ⟨?_, ?_⟩
  · intro c y hc hne hdist hy
    have hle := Set.hammingMinDist_le hy hc hne
    rw [hammingDist_comm] at hle
    omega
  · intro c₁ c₂ y hc₁ hc₂ hy₁ hy₂
    exact TauCeti.eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist
      (by omega) hc₁ hc₂ hy₁ hy₂

/-! ### Small-Order Counterexample at $n = 3$ ($G(\mathbb{Z}_3)$) -/

/-- For $n = 3$, $G(\mathbb{Z}_3)$ is acyclic (isomorphic to the $3$-vertex path $P_3$), so its
binary Euclidean dual incidence code is trivial (`⊥`) and has dimension `0`. -/
theorem finrank_dualBinaryCode_unitGraph_zmod_three :
    Module.finrank (ZMod 2)
        ((unitGraph (ZMod 3)).incidenceCode (ZMod 2)).euclideanDual =
      0 := by
  have hacyc : (unitGraph (ZMod 3)).IsAcyclic := by
    intro v c hc
    have hlen := hc.three_le_length
    have htr := hc.isTrail.length_le_card_edgeFinset
    have hcard : (unitGraph (ZMod 3)).edgeFinset.card = 2 := by decide
    omega
  have hbot : ((unitGraph (ZMod 3)).incidenceCode (ZMod 2)).euclideanDual = ⊥ := by
    by_contra hne
    exact not_isAcyclic_of_euclideanDual_incidenceCode_ne_bot _ (ZMod 2) hne hacyc
  rw [hbot, finrank_bot]

/-- Counterexample to the unrestricted $d(C_2(H)^\perp) = 3$ claim in Theorem 2.6: at $r = 1,
p_1 = 3, n_1 = 1$, the binary dual incidence code of $G(\mathbb{Z}_3)$ has minimum Hamming
distance `0 ≠ 3`. -/
theorem hammingMinDist_dualBinaryCode_unitGraph_zmod_three :
    Set.hammingMinDist
        (((unitGraph (ZMod 3)).incidenceCode (ZMod 2)).euclideanDual :
          Set ((unitGraph (ZMod 3)).edgeFinset → ZMod 2)) =
      0 := by
  have hacyc : (unitGraph (ZMod 3)).IsAcyclic := by
    intro v c hc
    have hlen := hc.three_le_length
    have htr := hc.isTrail.length_le_card_edgeFinset
    have hcard : (unitGraph (ZMod 3)).edgeFinset.card = 2 := by decide
    omega
  have hbot : ((unitGraph (ZMod 3)).incidenceCode (ZMod 2)).euclideanDual = ⊥ := by
    by_contra hne
    exact not_isAcyclic_of_euclideanDual_incidenceCode_ne_bot _ (ZMod 2) hne hacyc
  rw [hbot, Submodule.bot_coe, Set.hammingMinDist_singleton]

end BinaryIncidenceCodes

end Papers.arxiv_2503_03421
