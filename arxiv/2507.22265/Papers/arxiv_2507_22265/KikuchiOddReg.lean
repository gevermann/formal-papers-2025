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

public import Papers.arxiv_2507_22265.KikuchiOddDecomp
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Arity Doubled Kikuchi Vertices, Balanced Incidence, and Markov Regularization

Formalizes the HKM23 doubled-vertex paired Kikuchi matrix construction and trace moment analysis
for each peeling level `t ∈ {1, ..., k - 1}` of an odd-arity `k`-XOR instance
(`main.tex:565-618`, `643`):

- Vertices `OddKikuchiVert n r := {S : Finset (Fin n × Bool) // #S = r}` of cardinality
  `binom(2n, r)` and lifted sign vector `oddKikuchiLift x S = ∏ p ∈ S, signVal (x p.1)`.
- Balanced incidence for paired trimmed hyperedges `e₁(c) ⊔ e₂(c') ⊆ Fin n × Bool` of exact
  even size `2 * s` (`s = k - t`), exact cardinality `oddBalMult n r s`, and Markov
  regularization producing a canonical symmetric good-pair set `E_{j, c, c'}` of exact uniform
  size `oddGoodMult n r s = 2 * (oddBalMult n r s / 4)` with bucket-side degree `≤ Δ`.
- Symmetric paired Kikuchi matrix `A^{(t)}_b` and reweighted matrix `B^{(t)}_b`, exact
  quadratic-form identity, and reweighted spectral bound on each level's squared contribution.
- Exact 2-type guided-walk trace moment bound under `(4 * p)`-wise `η`-biased distributions:
  `E[trace ((B^{(t)}_b) ^ (2 * p))] ≤ binom(2n, r) * (32 * p * Δ / d_t) ^ p + η * binom(2n, r)`.
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Cslib.BitString
open scoped BigOperators

/-! ### Doubled Kikuchi Vertices, Paired Edges, and Balanced Incidence -/

/-- Level-`r` vertices of the odd-arity Kikuchi graph: `r`-subsets of `Fin n × Bool`
(`main.tex:569`). -/
abbrev OddKikuchiVert (n r : ℕ) := { S : Finset (Fin n × Bool) // #S = r }

/-- Cardinality of `OddKikuchiVert n r` is `(2 * n).choose r`. -/
theorem card_oddKikuchiVert (n r : ℕ) :
    Fintype.card (OddKikuchiVert n r) = (2 * n).choose r := by
  have hcard : Fintype.card (Fin n × Bool) = 2 * n := by
    simp [Fintype.card_prod, mul_comm]
  have hfilt : (univ.filter (fun S : Finset (Fin n × Bool) ↦ #S = r)) =
      (univ : Finset (Fin n × Bool)).powersetCard r := by
    ext S; simp [mem_powersetCard]
  rw [Fintype.card_subtype, hfilt, Finset.card_powersetCard, card_univ, hcard]

/-- Lifted sign vector `x^{⊙ r}_S = ∏ p ∈ S, signVal (x p.1)` (`main.tex:590`). -/
def oddKikuchiLift {n r : ℕ} (x : Fin n → Bool) (S : OddKikuchiVert n r) : ℝ :=
  ∏ p ∈ S.1, signVal (x p.1)

/-- Every entry of `oddKikuchiLift x` has absolute value `1`. -/
theorem abs_oddKikuchiLift {n r : ℕ} (x : Fin n → Bool) (S : OddKikuchiVert n r) :
    |oddKikuchiLift x S| = 1 := by
  unfold oddKikuchiLift
  rw [abs_prod]
  simp [abs_signVal]

/-- Trimmed edge `e'_c = H.edges c \ bkt.core` of a clause in bucket `bkt`. -/
def trimEdge {k n m : ℕ} (H : UniformMultiHypergraph k n m) (bkt : PeelBucket n m)
    (c : Fin m) : Finset (Fin n) :=
  H.edges c \ bkt.core

/-- Formula for `trimEdge`. -/
theorem trimEdge_eq {k n m : ℕ} (H : UniformMultiHypergraph k n m) (bkt : PeelBucket n m)
    (c : Fin m) : trimEdge H bkt c = H.edges c \ bkt.core := by
  rfl

/-- First-copy lifted edge `e₁(c) = (H.edges c \ bkt.core) × {false}` on `Fin n × Bool`. -/
def copy1Edge {k n m : ℕ} (H : UniformMultiHypergraph k n m) (bkt : PeelBucket n m)
    (c : Fin m) : Finset (Fin n × Bool) :=
  (trimEdge H bkt c).image (fun v ↦ (v, false))

/-- Second-copy lifted edge `e₂(c') = (H.edges c' \ bkt.core) × {true}` on `Fin n × Bool`. -/
def copy2Edge {k n m : ℕ} (H : UniformMultiHypergraph k n m) (bkt : PeelBucket n m)
    (c' : Fin m) : Finset (Fin n × Bool) :=
  (trimEdge H bkt c').image (fun v ↦ (v, true))

/-- Paired lifted edge `e₁(c) ∪ e₂(c')` on `Fin n × Bool`. -/
def pairEdge {k n m : ℕ} (H : UniformMultiHypergraph k n m) (bkt : PeelBucket n m)
    (c c' : Fin m) : Finset (Fin n × Bool) :=
  copy1Edge H bkt c ∪ copy2Edge H bkt c'

/-- Formula for `pairEdge`. -/
theorem pairEdge_eq {k n m : ℕ} (H : UniformMultiHypergraph k n m) (bkt : PeelBucket n m)
    (c c' : Fin m) : pairEdge H bkt c c' = copy1Edge H bkt c ∪ copy2Edge H bkt c' := by
  rfl

/-- Copy-1 and copy-2 edges are always disjoint (`false ≠ true`). -/
theorem disjoint_copy1Edge_copy2Edge {k n m : ℕ} (H : UniformMultiHypergraph k n m)
    (bkt : PeelBucket n m) (c c' : Fin m) :
    Disjoint (copy1Edge H bkt c) (copy2Edge H bkt c') := by
  rw [disjoint_left]
  intro p hp1 hp2
  obtain ⟨v1, _, rfl⟩ := mem_image.mp hp1
  obtain ⟨v2, _, hEq⟩ := mem_image.mp hp2
  exact Bool.false_ne_true (congrArg Prod.snd hEq).symm

/-- Cardinality of `trimEdge H bkt c` is `k - t` when `#bkt.core = t` and `bkt.core ⊆ H.edges c`. -/
theorem card_trimEdge {k n m t : ℕ} {H : UniformMultiHypergraph k n m} {bkt : PeelBucket n m}
    {c : Fin m} (hcore : #bkt.core = t) (hsub : bkt.core ⊆ H.edges c) :
    #(trimEdge H bkt c) = k - t := by
  unfold trimEdge
  rw [card_sdiff_of_subset hsub, H.card_eq c, hcore]

/-- Cardinality of `copy1Edge H bkt c` equals `#(trimEdge H bkt c)`. -/
theorem card_copy1Edge {k n m : ℕ} (H : UniformMultiHypergraph k n m) (bkt : PeelBucket n m)
    (c : Fin m) : #(copy1Edge H bkt c) = #(trimEdge H bkt c) :=
  card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)

/-- Cardinality of `copy2Edge H bkt c'` equals `#(trimEdge H bkt c')`. -/
theorem card_copy2Edge {k n m : ℕ} (H : UniformMultiHypergraph k n m) (bkt : PeelBucket n m)
    (c' : Fin m) : #(copy2Edge H bkt c') = #(trimEdge H bkt c') :=
  card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)

/-- Cardinality of `pairEdge H bkt c c'` is `2 * (k - t)`. -/
theorem card_pairEdge {k n m t : ℕ} {H : UniformMultiHypergraph k n m} {bkt : PeelBucket n m}
    {c c' : Fin m} (hcore : #bkt.core = t) (hsub1 : bkt.core ⊆ H.edges c)
    (hsub2 : bkt.core ⊆ H.edges c') :
    #(pairEdge H bkt c c') = 2 * (k - t) := by
  unfold pairEdge
  rw [card_union_of_disjoint (disjoint_copy1Edge_copy2Edge H bkt c c'),
    card_copy1Edge, card_copy2Edge, card_trimEdge hcore hsub1, card_trimEdge hcore hsub2]
  omega

/-- Balanced incidence predicate between a vertex `S ⊆ Fin n × Bool` and disjoint `s`-sets
`e₁, e₂`: `(#(S ∩ e₁), #(S ∩ e₂)) ∈ {(⌊s/2⌋, ⌈s/2⌉), (⌈s/2⌉, ⌊s/2⌋)}`. -/
def IsBalancedInc {n : ℕ} (s : ℕ) (e₁ e₂ S : Finset (Fin n × Bool)) : Prop :=
  (#(S ∩ e₁) = s / 2 ∧ #(S ∩ e₂) = s - s / 2) ∨
    (#(S ∩ e₁) = s - s / 2 ∧ #(S ∩ e₂) = s / 2)

/-- Decidability of `IsBalancedInc`. -/
instance instDecidableIsBalancedInc {n : ℕ} (s : ℕ) (e₁ e₂ S : Finset (Fin n × Bool)) :
    Decidable (IsBalancedInc s e₁ e₂ S) :=
  inferInstanceAs (Decidable ((#(S ∩ e₁) = s / 2 ∧ #(S ∩ e₂) = s - s / 2) ∨
    (#(S ∩ e₁) = s - s / 2 ∧ #(S ∩ e₂) = s / 2)))

/-- Balanced incidence implies `#(S ∩ (e₁ ∪ e₂)) = s`. -/
theorem card_inter_union_of_isBalancedInc {n s : ℕ} {e₁ e₂ S : Finset (Fin n × Bool)}
    (hdisj : Disjoint e₁ e₂) (hbal : IsBalancedInc s e₁ e₂ S) :
    #(S ∩ (e₁ ∪ e₂)) = s := by
  rw [inter_union_distrib_left,
    card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right)]
  rcases hbal with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Balanced incidence implies at least `s / 2` vertices in `e₁`. -/
theorem IsBalancedInc.half_le_inter_left {n s : ℕ} {e₁ e₂ S : Finset (Fin n × Bool)}
    (hbal : IsBalancedInc s e₁ e₂ S) : s / 2 ≤ #(S ∩ e₁) := by
  rcases hbal with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- Balanced incidence implies at least `s / 2` vertices in `e₂`. -/
theorem IsBalancedInc.half_le_inter_right {n s : ℕ} {e₁ e₂ S : Finset (Fin n × Bool)}
    (hbal : IsBalancedInc s e₁ e₂ S) : s / 2 ≤ #(S ∩ e₂) := by
  rcases hbal with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

/-- Symmetric difference with `e₁ ∪ e₂` preserves vertex cardinality `r` under balanced
incidence. -/
theorem card_symmDiff_of_isBalancedInc {n r s : ℕ} {e₁ e₂ S : Finset (Fin n × Bool)}
    (hS : #S = r) (he₁ : #e₁ = s) (he₂ : #e₂ = s) (hdisj : Disjoint e₁ e₂)
    (hbal : IsBalancedInc s e₁ e₂ S) :
    #(symmDiff S (e₁ ∪ e₂)) = r := by
  have hE : #(e₁ ∪ e₂) = 2 * s := by rw [card_union_of_disjoint hdisj, he₁, he₂]; omega
  have hinter : #(S ∩ (e₁ ∪ e₂)) = s := card_inter_union_of_isBalancedInc hdisj hbal
  have hsd : #(symmDiff S (e₁ ∪ e₂)) = #(S \ (e₁ ∪ e₂)) + #((e₁ ∪ e₂) \ S) := by
    rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := card_sdiff_add_card_inter S (e₁ ∪ e₂)
  have h2 := card_sdiff_add_card_inter (e₁ ∪ e₂) S
  rw [inter_comm] at h2
  omega

/-- Balanced incidence is preserved under `S ↦ symmDiff S (e₁ ∪ e₂)`. -/
theorem isBalancedInc_symmDiff {n s : ℕ} {e₁ e₂ S : Finset (Fin n × Bool)}
    (he₁ : #e₁ = s) (he₂ : #e₂ = s) (hdisj : Disjoint e₁ e₂)
    (hbal : IsBalancedInc s e₁ e₂ S) :
    IsBalancedInc s e₁ e₂ (symmDiff S (e₁ ∪ e₂)) := by
  have h1 : symmDiff S (e₁ ∪ e₂) ∩ e₁ = e₁ \ (S ∩ e₁) := by
    ext p
    simp only [mem_inter, mem_symmDiff, mem_union, mem_sdiff]
    have hnd : p ∈ e₁ → p ∉ e₂ := fun hp ↦ disjoint_left.mp hdisj hp
    tauto
  have h2 : symmDiff S (e₁ ∪ e₂) ∩ e₂ = e₂ \ (S ∩ e₂) := by
    ext p
    simp only [mem_inter, mem_symmDiff, mem_union, mem_sdiff]
    have hnd : p ∈ e₂ → p ∉ e₁ := fun hp ↦ disjoint_right.mp hdisj hp
    tauto
  have hc1 : #(symmDiff S (e₁ ∪ e₂) ∩ e₁) = s - #(S ∩ e₁) := by
    rw [h1, card_sdiff_of_subset inter_subset_right, he₁]
  have hc2 : #(symmDiff S (e₁ ∪ e₂) ∩ e₂) = s - #(S ∩ e₂) := by
    rw [h2, card_sdiff_of_subset inter_subset_right, he₂]
  unfold IsBalancedInc at hbal ⊢
  rcases hbal with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · right; constructor <;> omega
  · left; constructor <;> omega

/-- When `1 ≤ s`, `symmDiff S (e₁ ∪ e₂) ≠ S` for disjoint `s`-sets `e₁, e₂`. -/
theorem symmDiff_union_ne_self {n s : ℕ} (hs : 1 ≤ s) {e₁ e₂ S : Finset (Fin n × Bool)}
    (he₁ : #e₁ = s) : symmDiff S (e₁ ∪ e₂) ≠ S := by
  intro hEq
  have hE0 : e₁ ∪ e₂ = ∅ := by
    have := congrArg (symmDiff S) hEq
    simpa [symmDiff_symmDiff_cancel_left] using this
  have he10 : e₁ = ∅ := subset_empty.mp (subset_union_left.trans hE0.subset)
  rw [he10, card_empty] at he₁
  omega

/-- Lifted sign-vector product identity across a paired Kikuchi edge:
`oddKikuchiLift x S * oddKikuchiLift x T = chi ℝ (trimEdge c) x * chi ℝ (trimEdge c') x`. -/
theorem oddKikuchiLift_mul_eq_chi_trim {k n m r : ℕ} (H : UniformMultiHypergraph k n m)
    (bkt : PeelBucket n m) (c c' : Fin m) (x : Fin n → Bool)
    (S T : OddKikuchiVert n r) (hST : T.1 = symmDiff S.1 (pairEdge H bkt c c')) :
    oddKikuchiLift x S * oddKikuchiLift x T =
      chi ℝ (trimEdge H bkt c) x * chi ℝ (trimEdge H bkt c') x := by
  have hprod_sd : (∏ p ∈ S.1, signVal (x p.1)) * (∏ p ∈ T.1, signVal (x p.1)) =
      ∏ p ∈ pairEdge H bkt c c', signVal (x p.1) := by
    have hE : pairEdge H bkt c c' = symmDiff S.1 T.1 := by
      rw [hST, symmDiff_symmDiff_cancel_left]
    rw [hE]
    have hS : S.1 = (S.1 \ T.1) ∪ (S.1 ∩ T.1) := (sdiff_union_inter S.1 T.1).symm
    have hT : T.1 = (T.1 \ S.1) ∪ (S.1 ∩ T.1) := by
      rw [inter_comm]; exact (sdiff_union_inter T.1 S.1).symm
    have hd1 : Disjoint (S.1 \ T.1) (S.1 ∩ T.1) := disjoint_sdiff_inter S.1 T.1
    have hd2 : Disjoint (T.1 \ S.1) (S.1 ∩ T.1) := by
      rw [inter_comm]; exact disjoint_sdiff_inter T.1 S.1
    have hd3 : Disjoint (S.1 \ T.1) (T.1 \ S.1) := disjoint_sdiff_sdiff
    have hsd : symmDiff S.1 T.1 = (S.1 \ T.1) ∪ (T.1 \ S.1) := Finset.symmDiff_def S.1 T.1
    conv_lhs => arg 1; rw [hS]
    conv_lhs => arg 2; rw [hT]
    rw [prod_union hd1, prod_union hd2, hsd, prod_union hd3]
    have hsq : (∏ p ∈ S.1 ∩ T.1, signVal (x p.1)) * (∏ p ∈ S.1 ∩ T.1, signVal (x p.1)) = 1 := by
      rw [← prod_mul_distrib]
      exact prod_eq_one fun p _ ↦ by simp [signVal_mul_signVal]
    calc ((∏ p ∈ S.1 \ T.1, signVal (x p.1)) * ∏ p ∈ S.1 ∩ T.1, signVal (x p.1)) *
          ((∏ p ∈ T.1 \ S.1, signVal (x p.1)) * ∏ p ∈ S.1 ∩ T.1, signVal (x p.1))
        = (∏ p ∈ S.1 \ T.1, signVal (x p.1)) * (∏ p ∈ T.1 \ S.1, signVal (x p.1)) *
            ((∏ p ∈ S.1 ∩ T.1, signVal (x p.1)) * ∏ p ∈ S.1 ∩ T.1, signVal (x p.1)) := by ring
      _ = (∏ p ∈ S.1 \ T.1, signVal (x p.1)) * (∏ p ∈ T.1 \ S.1, signVal (x p.1)) := by
            rw [hsq, mul_one]
  unfold oddKikuchiLift
  rw [hprod_sd]
  unfold pairEdge
  rw [prod_union (disjoint_copy1Edge_copy2Edge H bkt c c')]
  unfold copy1Edge copy2Edge
  rw [prod_image (fun _ _ _ _ h ↦ congrArg Prod.fst h),
    prod_image (fun _ _ _ _ h ↦ congrArg Prod.fst h)]
  simp only [chi_eq_prod_signVal]

/-! ### Exact Balanced-Incidence Cardinality and Disjoint-Subset Inclusion Count -/

/-- Balanced split coefficient for a pair of `s`-sets: `(s.choose (s/2)) ^ 2` when `s` is even,
and `2 * s.choose (s/2) * s.choose (s - s/2)` when `s` is odd. -/
def oddBalCoeff (s : ℕ) : ℕ :=
  if s / 2 = s - s / 2 then (s.choose (s / 2)) ^ 2
  else 2 * s.choose (s / 2) * s.choose (s - s / 2)

/-- Formula for `oddBalCoeff`. -/
theorem oddBalCoeff_eq (s : ℕ) :
    oddBalCoeff s =
      if s / 2 = s - s / 2 then (s.choose (s / 2)) ^ 2
      else 2 * s.choose (s / 2) * s.choose (s - s / 2) := by
  rfl

/-- Exact number of level-`r` vertices balanced-incident to a fixed pair of disjoint `s`-sets. -/
def oddBalMult (n r s : ℕ) : ℕ :=
  oddBalCoeff s * (2 * n - 2 * s).choose (r - s)

/-- Formula for `oddBalMult`. -/
theorem oddBalMult_eq (n r s : ℕ) :
    oddBalMult n r s = oddBalCoeff s * (2 * n - 2 * s).choose (r - s) := by
  rfl

/-- Canonical regularized multiplicity `α'_t = 2 * (oddBalMult n r s / 4)` per ordered clause
pair `(c, c')` in a bucket. -/
def oddGoodMult (n r s : ℕ) : ℕ :=
  2 * (oddBalMult n r s / 4)

/-- Formula for `oddGoodMult`. -/
theorem oddGoodMult_eq (n r s : ℕ) :
    oddGoodMult n r s = 2 * (oddBalMult n r s / 4) := by
  rfl

/-- `oddBalCoeff s` is always positive. -/
theorem oddBalCoeff_pos (s : ℕ) : 0 < oddBalCoeff s := by
  unfold oddBalCoeff
  split_ifs
  · exact pow_pos (Nat.choose_pos (Nat.div_le_self s 2)) 2
  · have h1 := Nat.choose_pos (Nat.div_le_self s 2)
    have h2 := Nat.choose_pos (Nat.sub_le s (s / 2))
    positivity

/-- Exact count of `r`-subsets `S ⊆ Fin n × Bool` satisfying `IsBalancedInc s e₁ e₂ S` and
containing a fixed disjoint set `Z` (`Disjoint Z (e₁ ∪ e₂)`): equals
`oddBalCoeff s * (2 * n - 2 * s - #Z).choose (r - s - #Z)` whenever `s + #Z ≤ r`. -/
theorem card_balancedInc_superset {n r s : ℕ} {e₁ e₂ Z : Finset (Fin n × Bool)}
    (he₁ : #e₁ = s) (he₂ : #e₂ = s) (hdisj : Disjoint e₁ e₂)
    (hZdisj : Disjoint Z (e₁ ∪ e₂)) (hsZr : s + #Z ≤ r) :
    #({S : OddKikuchiVert n r | IsBalancedInc s e₁ e₂ S.1 ∧ Z ⊆ S.1} :
        Finset (OddKikuchiVert n r)) =
      oddBalCoeff s * (2 * n - 2 * s - #Z).choose (r - s - #Z) := by
  classical
  let U : Finset (Fin n × Bool) := (univ \ (e₁ ∪ e₂)) \ Z
  have hUcard : #U = 2 * n - 2 * s - #Z := by
    have hEcard : #(e₁ ∪ e₂) = 2 * s := by rw [card_union_of_disjoint hdisj, he₁, he₂]; omega
    have hZsub : Z ⊆ univ \ (e₁ ∪ e₂) := by
      intro p hp
      exact mem_sdiff.mpr ⟨mem_univ p, fun hE ↦ disjoint_left.mp hZdisj hp hE⟩
    rw [card_sdiff_of_subset hZsub, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm, hEcard]
  -- Count `S` with fixed intersection sizes `(a, b)` on `(e₁, e₂)` where `a + b = s`
  have hfixed : ∀ a b : ℕ, a + b = s →
      #({S : OddKikuchiVert n r | #(S.1 ∩ e₁) = a ∧ #(S.1 ∩ e₂) = b ∧ Z ⊆ S.1} :
          Finset (OddKikuchiVert n r)) =
        (#e₁).choose a * (#e₂).choose b * (#U).choose (r - s - #Z) := by
    -- Wait: express via powersetCard bijection
    intro a b hab
    let P := (e₁.powersetCard a ×ˢ e₂.powersetCard b) ×ˢ U.powersetCard (r - s - #Z)
    let toV : ((Finset (Fin n × Bool) × Finset (Fin n × Bool)) × Finset (Fin n × Bool)) →
        Finset (Fin n × Bool) :=
      fun t ↦ (t.1.1 ∪ t.1.2) ∪ (Z ∪ t.2)
    have hmem_toV : ∀ t ∈ P,
        #(toV t) = r ∧ #(toV t ∩ e₁) = a ∧ #(toV t ∩ e₂) = b ∧ Z ⊆ toV t := by
      intro ⟨⟨A, B⟩, C⟩ ht
      simp only [P, mem_product, mem_powersetCard] at ht
      rcases ht with ⟨⟨⟨hAe₁, hAc⟩, ⟨hBe₂, hBc⟩⟩, ⟨hCU, hCc⟩⟩
      have hdAB : Disjoint A B := hdisj.mono hAe₁ hBe₂
      have hdZC : Disjoint Z C := disjoint_sdiff.mono_right hCU
      have hCU' : Disjoint C (e₁ ∪ e₂) := by
        rw [disjoint_left]
        intro p hp hE
        exact (mem_sdiff.mp (mem_sdiff.mp (hCU hp)).1).2 hE
      have hdAB_ZC : Disjoint (A ∪ B) (Z ∪ C) := by
        refine disjoint_union_left.mpr ⟨?_, ?_⟩
        · exact disjoint_union_right.mpr
            ⟨(hZdisj.symm.mono_left (hAe₁.trans subset_union_left)),
             (hCU'.symm.mono_left (hAe₁.trans subset_union_left))⟩
        · exact disjoint_union_right.mpr
            ⟨(hZdisj.symm.mono_left (hBe₂.trans subset_union_right)),
             (hCU'.symm.mono_left (hBe₂.trans subset_union_right))⟩
      have hcard : #(toV ((A, B), C)) = r := by
        simp only [toV]
        rw [card_union_of_disjoint hdAB_ZC, card_union_of_disjoint hdAB,
          card_union_of_disjoint hdZC, hAc, hBc, hCc]
        omega
      have hi1 : toV ((A, B), C) ∩ e₁ = A := by
        ext p
        simp only [toV, mem_inter, mem_union]
        constructor
        · rintro ⟨(hpA | hpB) | (hpZ | hpC), hpe₁⟩
          · exact hpA
          · exact absurd (hBe₂ hpB) (disjoint_left.mp hdisj hpe₁)
          · exact absurd (mem_union_left _ hpe₁) (disjoint_left.mp hZdisj hpZ)
          · exact absurd (mem_union_left _ hpe₁) (disjoint_left.mp hCU' hpC)
        · intro hpA
          exact ⟨Or.inl (Or.inl hpA), hAe₁ hpA⟩
      have hi2 : toV ((A, B), C) ∩ e₂ = B := by
        ext p
        simp only [toV, mem_inter, mem_union]
        constructor
        · rintro ⟨(hpA | hpB) | (hpZ | hpC), hpe₂⟩
          · exact absurd (hAe₁ hpA) (disjoint_right.mp hdisj hpe₂)
          · exact hpB
          · exact absurd (mem_union_right _ hpe₂) (disjoint_left.mp hZdisj hpZ)
          · exact absurd (mem_union_right _ hpe₂) (disjoint_left.mp hCU' hpC)
        · intro hpB
          exact ⟨Or.inl (Or.inr hpB), hBe₂ hpB⟩
      refine ⟨hcard, by rw [hi1, hAc], by rw [hi2, hBc], ?_⟩
      exact subset_union_left.trans subset_union_right
    -- Use `card_bij` from `P` to the filtered `OddKikuchiVert` finset
    have hbij : #P =
        #({S : OddKikuchiVert n r | #(S.1 ∩ e₁) = a ∧ #(S.1 ∩ e₂) = b ∧ Z ⊆ S.1} :
            Finset (OddKikuchiVert n r)) := by
      refine card_bij (fun t ht ↦ ⟨toV t, (hmem_toV t ht).1⟩) ?_ ?_ ?_
      · intro t ht
        have hm := hmem_toV t ht
        exact mem_filter.mpr ⟨mem_univ _, hm.2⟩
      · intro ⟨⟨A₁, B₁⟩, C₁⟩ h₁ ⟨⟨A₂, B₂⟩, C₂⟩ h₂ hEq
        have hS : toV ((A₁, B₁), C₁) = toV ((A₂, B₂), C₂) := congrArg Subtype.val hEq
        simp only [P, mem_product, mem_powersetCard] at h₁ h₂
        have hA : A₁ = A₂ := by
          ext p
          have := congrArg (fun X ↦ p ∈ X ∩ e₁) hS
          have hi1 : ∀ A B C, A ⊆ e₁ → B ⊆ e₂ → C ⊆ U → (toV ((A, B), C) ∩ e₁ = A) := by
            intro A B C hA hB hC
            ext q
            simp only [toV, mem_inter, mem_union]
            constructor
            · rintro ⟨(hqA | hqB) | (hqZ | hqC), hqe₁⟩
              · exact hqA
              · exact absurd (hB hqB) (disjoint_left.mp hdisj hqe₁)
              · exact absurd (mem_union_left _ hqe₁) (disjoint_left.mp hZdisj hqZ)
              · exact absurd (mem_union_left _ hqe₁)
                  (mem_sdiff.mp (mem_sdiff.mp (hC hqC)).1).2
            · intro hqA; exact ⟨Or.inl (Or.inl hqA), hA hqA⟩
          rw [hi1 A₁ B₁ C₁ h₁.1.1.1 h₁.1.2.1 h₁.2.1,
              hi1 A₂ B₂ C₂ h₂.1.1.1 h₂.1.2.1 h₂.2.1] at this
          exact eq_iff_iff.mp this
        have hB : B₁ = B₂ := by
          ext p
          have := congrArg (fun X ↦ p ∈ X ∩ e₂) hS
          have hi2 : ∀ A B C, A ⊆ e₁ → B ⊆ e₂ → C ⊆ U → (toV ((A, B), C) ∩ e₂ = B) := by
            intro A B C hA hB hC
            ext q
            simp only [toV, mem_inter, mem_union]
            constructor
            · rintro ⟨(hqA | hqB) | (hqZ | hqC), hqe₂⟩
              · exact absurd (hA hqA) (disjoint_right.mp hdisj hqe₂)
              · exact hqB
              · exact absurd (mem_union_right _ hqe₂) (disjoint_left.mp hZdisj hqZ)
              · exact absurd (mem_union_right _ hqe₂)
                  (mem_sdiff.mp (mem_sdiff.mp (hC hqC)).1).2
            · intro hqB; exact ⟨Or.inl (Or.inr hqB), hB hqB⟩
          rw [hi2 A₁ B₁ C₁ h₁.1.1.1 h₁.1.2.1 h₁.2.1,
              hi2 A₂ B₂ C₂ h₂.1.1.1 h₂.1.2.1 h₂.2.1] at this
          exact eq_iff_iff.mp this
        have hC : C₁ = C₂ := by
          ext p
          have := congrArg (fun X ↦ p ∈ X ∩ U) hS
          have hiU : ∀ A B C, A ⊆ e₁ → B ⊆ e₂ → C ⊆ U → (toV ((A, B), C) ∩ U = C) := by
            intro A B C hA hB hC
            ext q
            simp only [toV, mem_inter, mem_union]
            constructor
            · rintro ⟨(hqA | hqB) | (hqZ | hqC), hqU⟩
              · exact absurd (mem_union_left _ (hA hqA)) (mem_sdiff.mp (mem_sdiff.mp hqU).1).2
              · exact absurd (mem_union_right _ (hB hqB)) (mem_sdiff.mp (mem_sdiff.mp hqU).1).2
              · exact absurd hqZ (mem_sdiff.mp hqU).2
              · exact hqC
            · intro hqC; exact ⟨Or.inr (Or.inr hqC), hC hqC⟩
          rw [hiU A₁ B₁ C₁ h₁.1.1.1 h₁.1.2.1 h₁.2.1,
              hiU A₂ B₂ C₂ h₂.1.1.1 h₂.1.2.1 h₂.2.1] at this
          exact eq_iff_iff.mp this
        simp [hA, hB, hC]
      · intro S hS
        have hS' := (mem_filter.mp hS).2
        let A := S.1 ∩ e₁
        let B := S.1 ∩ e₂
        let C := S.1 ∩ U
        have hCcard : #C = r - s - #Z := by
          have hpart : S.1 = (A ∪ B) ∪ (Z ∪ C) := by
            ext p
            simp only [A, B, C, U, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
            constructor
            · intro hpS
              by_cases h1 : p ∈ e₁
              · exact Or.inl (Or.inl ⟨hpS, h1⟩)
              · by_cases h2 : p ∈ e₂
                · exact Or.inl (Or.inr ⟨hpS, h2⟩)
                · by_cases hZ : p ∈ Z
                  · exact Or.inr (Or.inl hZ)
                  · exact Or.inr (Or.inr ⟨hpS, ⟨by simp [h1, h2], hZ⟩⟩)
            · rintro ((⟨hpS, _⟩ | ⟨hpS, _⟩) | (hpZ | ⟨hpS, _⟩))
              · exact hpS
              · exact hpS
              · exact hS'.2.2 hpZ
              · exact hpS
          have hdAB : Disjoint A B := hdisj.mono inter_subset_right inter_subset_right
          have hdZC : Disjoint Z C := disjoint_sdiff.mono_right inter_subset_right
          have hd1 : Disjoint (A ∪ B) (Z ∪ C) := by
            refine disjoint_union_left.mpr ⟨?_, ?_⟩
            · refine disjoint_union_right.mpr ⟨?_, ?_⟩
              · exact hZdisj.symm.mono_left (inter_subset_right.trans subset_union_left)
              · rw [disjoint_left]
                intro p hpA hpC
                exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hpC).2).1).2
                  (mem_union_left _ (mem_inter.mp hpA).2)
            · refine disjoint_union_right.mpr ⟨?_, ?_⟩
              · exact hZdisj.symm.mono_left (inter_subset_right.trans subset_union_right)
              · rw [disjoint_left]
                intro p hpB hpC
                exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hpC).2).1).2
                  (mem_union_right _ (mem_inter.mp hpB).2)
          have hc := congrArg Finset.card hpart
          rw [S.2, card_union_of_disjoint hd1, card_union_of_disjoint hdAB,
            card_union_of_disjoint hdZC, hS'.1, hS'.2.1] at hc
          omega
        refine ⟨((A, B), C), ?_, Subtype.ext ?_⟩
        · simp only [P, mem_product, mem_powersetCard]
          exact ⟨⟨⟨inter_subset_right, hS'.1⟩, ⟨inter_subset_right, hS'.2.1⟩⟩,
            ⟨inter_subset_right, hCcard⟩⟩
        · ext p
          simp only [toV, A, B, C, U, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
          constructor
          · rintro ((⟨hpS, _⟩ | ⟨hpS, _⟩) | (hpZ | ⟨hpS, _⟩))
            · exact hpS
            · exact hpS
            · exact hS'.2.2 hpZ
            · exact hpS
          · intro hpS
            by_cases h1 : p ∈ e₁
            · exact Or.inl (Or.inl ⟨hpS, h1⟩)
            · by_cases h2 : p ∈ e₂
              · exact Or.inl (Or.inr ⟨hpS, h2⟩)
              · by_cases hZ : p ∈ Z
                · exact Or.inr (Or.inl hZ)
                · exact Or.inr (Or.inr ⟨hpS, ⟨by simp [h1, h2], hZ⟩⟩)
    rw [← hbij]
    simp only [P, card_product, card_powersetCard]
  -- Assemble `oddBalCoeff s` from the two balanced cases
  unfold oddBalCoeff
  by_cases hsame : s / 2 = s - s / 2
  · rw [ite_eq_left hsame]
    have hfilt :
        (univ.filter fun S : OddKikuchiVert n r ↦ IsBalancedInc s e₁ e₂ S.1 ∧ Z ⊆ S.1) =
        (univ.filter fun S : OddKikuchiVert n r ↦
          #(S.1 ∩ e₁) = s / 2 ∧ #(S.1 ∩ e₂) = s / 2 ∧ Z ⊆ S.1) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, IsBalancedInc, ← hsame, or_self, and_assoc]
    rw [hfilt, hfixed (s / 2) (s / 2) (by omega), he₁, he₂, hUcard, sq]
  · rw [ite_eq_right hsame]
    let F₁ : Finset (OddKikuchiVert n r) :=
      univ.filter (fun S ↦ #(S.1 ∩ e₁) = s / 2 ∧ #(S.1 ∩ e₂) = s - s / 2 ∧ Z ⊆ S.1)
    let F₂ : Finset (OddKikuchiVert n r) :=
      univ.filter (fun S ↦ #(S.1 ∩ e₁) = s - s / 2 ∧ #(S.1 ∩ e₂) = s / 2 ∧ Z ⊆ S.1)
    have hdisjF : Disjoint F₁ F₂ := by
      rw [disjoint_left]
      intro S h1 h2
      have ha := (mem_filter.mp h1).2.1
      have hb := (mem_filter.mp h2).2.1
      exact hsame (ha.symm.trans hb)
    have hunion :
        (univ.filter fun S : OddKikuchiVert n r ↦ IsBalancedInc s e₁ e₂ S.1 ∧ Z ⊆ S.1) =
        F₁ ∪ F₂ := by
      ext S
      rw [mem_filter, mem_union, mem_filter, mem_filter]
      simp only [mem_univ, true_and, IsBalancedInc]
      constructor
      · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hZ⟩
        · exact Or.inl ⟨h1, h2, hZ⟩
        · exact Or.inr ⟨h1, h2, hZ⟩
      · rintro (⟨h1, h2, hZ⟩ | ⟨h1, h2, hZ⟩)
        · exact ⟨Or.inl ⟨h1, h2⟩, hZ⟩
        · exact ⟨Or.inr ⟨h1, h2⟩, hZ⟩
    rw [hunion, card_union_of_disjoint hdisjF,
      hfixed (s / 2) (s - s / 2) (by omega), hfixed (s - s / 2) (s / 2) (by omega),
      he₁, he₂, hUcard]
    ring

/-- Exact count of all balanced-incident vertices (`Z = ∅` specialization). -/
theorem card_balancedInc {n r s : ℕ} {e₁ e₂ : Finset (Fin n × Bool)}
    (he₁ : #e₁ = s) (he₂ : #e₂ = s) (hdisj : Disjoint e₁ e₂) (hsr : s ≤ r) :
    #({S : OddKikuchiVert n r | IsBalancedInc s e₁ e₂ S.1} : Finset (OddKikuchiVert n r)) =
      oddBalMult n r s := by
  have h := card_balancedInc_superset (r := r) (Z := ∅) he₁ he₂ hdisj (disjoint_empty_left _)
    (by simpa using hsr)
  simpa [oddBalMult] using h

/-- Elementary binomial inclusion ratio bound:
`((2 * n - 2 * s - b).choose (r - s - b) : ℝ) ≤
((2 * r : ℝ) / n) ^ b * (2 * n - 2 * s).choose (r - s)`
whenever `s + b ≤ r`, `r ≤ n`, `4 * s + 2 * b ≤ 3 * n`, and `1 ≤ n`. -/
theorem choose_sdiff_le_two_mul_ratio_pow {n r s : ℕ} (hn : 1 ≤ n) (hrn : r ≤ n) :
    ∀ b : ℕ, s + b ≤ r → 4 * s + 2 * b ≤ 3 * n →
      ((2 * n - 2 * s - b).choose (r - s - b) : ℝ) ≤
        ((2 * (r : ℝ)) / n) ^ b * ((2 * n - 2 * s).choose (r - s) : ℝ)
  | 0, _, _ => by simp
  | b + 1, hsb, h2sb => by
    have ih := choose_sdiff_le_two_mul_ratio_pow (s := s) hn hrn b (by omega) (by omega)
    set A := 2 * n - 2 * s - b
    set C := r - s - b
    have h2A_ge : n ≤ 2 * A := by omega
    have hA_pos_nat : 1 ≤ A := by omega
    have hC_pos : 1 ≤ C := by omega
    have hC_le : C ≤ r := by omega
    have hstep_nat : A * (A - 1).choose (C - 1) = C * A.choose C := by
      have h1 := Nat.add_one_mul_choose_eq (A - 1) (C - 1)
      have hA1 : A - 1 + 1 = A := by omega
      have hC1 : C - 1 + 1 = C := by omega
      rw [hA1, hC1] at h1
      linarith
    have hA_pos : (0 : ℝ) < A := by exact_mod_cast hA_pos_nat
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hstep : (((A - 1).choose (C - 1) : ℕ) : ℝ) =
        ((C : ℝ) / A) * ((A.choose C : ℕ) : ℝ) := by
      have hR : (A : ℝ) * (((A - 1).choose (C - 1) : ℕ) : ℝ) =
          (C : ℝ) * ((A.choose C : ℕ) : ℝ) := by exact_mod_cast hstep_nat
      rw [div_mul_eq_mul_div, eq_div_iff hA_pos.ne']
      linarith
    have hratio : (C : ℝ) / A ≤ (2 * (r : ℝ)) / n := by
      have h1 : (C : ℝ) ≤ r := by exact_mod_cast hC_le
      have h2 : (n : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast h2A_ge
      rw [div_le_div_iff₀ hA_pos hn_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have hsubA : 2 * n - 2 * s - (b + 1) = A - 1 := by omega
    have hsubC : r - s - (b + 1) = C - 1 := by omega
    rw [hsubA, hsubC, hstep, pow_succ']
    calc ((C : ℝ) / A) * ((A.choose C : ℕ) : ℝ)
        ≤ ((2 * (r : ℝ)) / n) * ((A.choose C : ℕ) : ℝ) := by gcongr
      _ ≤ ((2 * (r : ℝ)) / n) *
            (((2 * (r : ℝ)) / n) ^ b * ((2 * n - 2 * s).choose (r - s) : ℝ)) := by gcongr
      _ = ((2 * (r : ℝ)) / n) * ((2 * (r : ℝ)) / n) ^ b *
            ((2 * n - 2 * s).choose (r - s) : ℝ) := by ring

/-! ### Bucket-Side Degree Counts and Markov Regularization -/

/-- Number of clauses `d ∈ bkt.clauses` whose copy-1 edge intersects `S` in at least `s / 2`
elements. -/
def bucketSideDeg1 {k n m : ℕ} (H : UniformMultiHypergraph k n m) (bkt : PeelBucket n m)
    (s : ℕ) (S : Finset (Fin n × Bool)) : ℕ :=
  #(bkt.clauses.filter (fun d ↦ s / 2 ≤ #(S ∩ copy1Edge H bkt d)))

/-- Formula for `bucketSideDeg1`. -/
theorem bucketSideDeg1_eq {k n m : ℕ} (H : UniformMultiHypergraph k n m) (bkt : PeelBucket n m)
    (s : ℕ) (S : Finset (Fin n × Bool)) :
    bucketSideDeg1 H bkt s S = #(bkt.clauses.filter (fun d ↦ s / 2 ≤ #(S ∩ copy1Edge H bkt d))) :=
  by rfl

/-- Number of clauses `d' ∈ bkt.clauses` whose copy-2 edge intersects `S` in at least `s / 2`
elements. -/
def bucketSideDeg2 {k n m : ℕ} (H : UniformMultiHypergraph k n m) (bkt : PeelBucket n m)
    (s : ℕ) (S : Finset (Fin n × Bool)) : ℕ :=
  #(bkt.clauses.filter (fun d' ↦ s / 2 ≤ #(S ∩ copy2Edge H bkt d')))

/-- Formula for `bucketSideDeg2`. -/
theorem bucketSideDeg2_eq {k n m : ℕ} (H : UniformMultiHypergraph k n m) (bkt : PeelBucket n m)
    (s : ℕ) (S : Finset (Fin n × Bool)) :
    bucketSideDeg2 H bkt s S =
      #(bkt.clauses.filter (fun d' ↦ s / 2 ≤ #(S ∩ copy2Edge H bkt d'))) := by
  rfl

/-- **Markov sum bound on `bucketSideDeg1` across all balanced-incident vertices `S`**:
Under the canonical HKM23 threshold schedule `τ = oddPeelThreshold k n r τ_base`, for any bucket
`bkt` at level `t ∈ [1, k - 1]` (`s = k - t`), any `c, c' ∈ bkt.clauses`, and `2 * k ≤ n`,
`s ≤ r ≤ n`:
`∑_{S balanced-inc to (c,c')} bucketSideDeg1 H bkt s S ≤ 2 * 8 ^ s * τ_base * oddBalMult n r s`. -/
theorem sum_bucketSideDeg1_le {k n m r τ_base t : ℕ}
    (hτb : 1 ≤ τ_base) (hr : 1 ≤ r) (hrn : r ≤ n) (h2kn : 2 * k ≤ n)
    (ht1 : 1 ≤ t) (htk : t ≤ k - 1)
    {H : UniformMultiHypergraph k n m}
    (P : OddPeelDecomp H (oddPeelThreshold k n r τ_base))
    {bkt : PeelBucket n m} (hbkt : bkt ∈ P.buckets t)
    {c c' : Fin m} (hc : c ∈ bkt.clauses) (hc' : c' ∈ bkt.clauses) :
    let s := k - t
    (∑ S : OddKikuchiVert n r with IsBalancedInc s (copy1Edge H bkt c) (copy2Edge H bkt c') S.1,
      (bucketSideDeg1 H bkt s S.1 : ℝ)) ≤
      2 * (8 : ℝ) ^ s * (τ_base : ℝ) * (oddBalMult n r s : ℝ) := by
  classical
  intro s
  let e₁ := copy1Edge H bkt c
  let e₂ := copy2Edge H bkt c'
  have hcore := P.core_card t ht1 htk bkt hbkt
  have he₁ : #e₁ = s := by
    rw [card_copy1Edge, card_trimEdge hcore (P.core_subset t ht1 htk bkt hbkt c hc)]
  have he₂ : #e₂ = s := by
    rw [card_copy2Edge, card_trimEdge hcore (P.core_subset t ht1 htk bkt hbkt c' hc')]
  have hdisj : Disjoint e₁ e₂ := disjoint_copy1Edge_copy2Edge H bkt c c'
  have hn1 : 1 ≤ n := hr.trans hrn
  -- Step 1: swap sums over `S` and `d ∈ bkt.clauses`
  have hswap :
      (∑ S : OddKikuchiVert n r with IsBalancedInc s e₁ e₂ S.1,
        (bucketSideDeg1 H bkt s S.1 : ℝ)) =
      ∑ d ∈ bkt.clauses,
        (#({S : OddKikuchiVert n r |
          IsBalancedInc s e₁ e₂ S.1 ∧ s / 2 ≤ #(S.1 ∩ copy1Edge H bkt d)} :
            Finset (OddKikuchiVert n r)) : ℝ) := by
    simp only [bucketSideDeg1, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_filter, sum_comm]
    refine sum_congr rfl fun S _ ↦ ?_
    by_cases h1 : IsBalancedInc s e₁ e₂ S.1 <;> simp [h1]
  rw [hswap]
  -- Step 2: cover `s / 2 ≤ #(S ∩ copy1Edge d)` by choosing `W ⊆ trimEdge d` of size `s / 2`
  have hper_d : ∀ d ∈ bkt.clauses,
      (#({S : OddKikuchiVert n r |
        IsBalancedInc s e₁ e₂ S.1 ∧ s / 2 ≤ #(S.1 ∩ copy1Edge H bkt d)} :
          Finset (OddKikuchiVert n r)) : ℝ) ≤
      ∑ W ∈ (trimEdge H bkt d).powersetCard (s / 2),
        ((2 * (r : ℝ)) / n) ^ #(W \ trimEdge H bkt c) * (oddBalMult n r s : ℝ) := by
    intro d hd
    have hcov : ({S : OddKikuchiVert n r |
          IsBalancedInc s e₁ e₂ S.1 ∧ s / 2 ≤ #(S.1 ∩ copy1Edge H bkt d)} :
            Finset (OddKikuchiVert n r)) ⊆
        ((trimEdge H bkt d).powersetCard (s / 2)).biUnion (fun W ↦
          univ.filter (fun S : OddKikuchiVert n r ↦
            IsBalancedInc s e₁ e₂ S.1 ∧
              (W \ trimEdge H bkt c).image (fun v ↦ (v, false)) ⊆ S.1)) := by
      intro S hS
      have hS' := (mem_filter.mp hS).2
      obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hS'.2
      let W : Finset (Fin n) := T.image Prod.fst
      have hWsub : W ⊆ trimEdge H bkt d := by
        intro v hv
        obtain ⟨p, hpT, rfl⟩ := mem_image.mp hv
        have hpE : p ∈ copy1Edge H bkt d := (mem_inter.mp (hTsub hpT)).2
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hpE
        exact hu
      have hWcard : #W = s / 2 := by
        rw [← hTcard]
        refine card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_
        have h1 := (mem_inter.mp (hTsub hp₁)).2
        have h2 := (mem_inter.mp (hTsub hp₂)).2
        obtain ⟨u₁, _, rfl⟩ := mem_image.mp h1
        obtain ⟨u₂, _, rfl⟩ := mem_image.mp h2
        dsimp only at hEq
        rw [hEq]
      refine mem_biUnion.mpr ⟨W, mem_powersetCard.mpr ⟨hWsub, hWcard⟩,
        mem_filter.mpr ⟨mem_univ _, hS'.1, ?_⟩⟩
      intro p hp
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
      have hvW : v ∈ W := (mem_sdiff.mp hv).1
      obtain ⟨q, hqT, hqv⟩ := mem_image.mp hvW
      have hqE := (mem_inter.mp (hTsub hqT)).2
      obtain ⟨u, _, rfl⟩ := mem_image.mp hqE
      dsimp only at hqv
      subst hqv
      exact (mem_inter.mp (hTsub hqT)).1
    calc (#({S : OddKikuchiVert n r |
            IsBalancedInc s e₁ e₂ S.1 ∧ s / 2 ≤ #(S.1 ∩ copy1Edge H bkt d)} :
              Finset (OddKikuchiVert n r)) : ℝ)
        ≤ (#(((trimEdge H bkt d).powersetCard (s / 2)).biUnion (fun W ↦
            univ.filter (fun S : OddKikuchiVert n r ↦
              IsBalancedInc s e₁ e₂ S.1 ∧
                (W \ trimEdge H bkt c).image (fun v ↦ (v, false)) ⊆ S.1))) : ℝ) := by
          exact_mod_cast card_le_card hcov
      _ ≤ ∑ W ∈ (trimEdge H bkt d).powersetCard (s / 2),
            (#(univ.filter (fun S : OddKikuchiVert n r ↦
              IsBalancedInc s e₁ e₂ S.1 ∧
                (W \ trimEdge H bkt c).image (fun v ↦ (v, false)) ⊆ S.1)) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ W ∈ (trimEdge H bkt d).powersetCard (s / 2),
            ((2 * (r : ℝ)) / n) ^ #(W \ trimEdge H bkt c) * (oddBalMult n r s : ℝ) := by
          refine sum_le_sum fun W hW ↦ ?_
          have hWcard : #W = s / 2 := (mem_powersetCard.mp hW).2
          let Z : Finset (Fin n × Bool) := (W \ trimEdge H bkt c).image (fun v ↦ (v, false))
          have hZcard : #Z = #(W \ trimEdge H bkt c) :=
            card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)
          have hZle : #Z ≤ s / 2 := hZcard ▸ (card_le_card sdiff_subset).trans_eq hWcard
          have hZdisj : Disjoint Z (e₁ ∪ e₂) := by
            rw [disjoint_left]
            intro p hpZ hpE
            obtain ⟨v, hv, rfl⟩ := mem_image.mp hpZ
            rcases mem_union.mp hpE with hp1 | hp2
            · obtain ⟨u, hu, hEq⟩ := mem_image.mp hp1
              have hvu : u = v := congrArg Prod.fst hEq
              exact (mem_sdiff.mp hv).2 (hvu ▸ hu)
            · obtain ⟨u, _, hEq⟩ := mem_image.mp hp2
              exact Bool.false_ne_true (congrArg Prod.snd hEq).symm
          have h2sb : 4 * s + 2 * #Z ≤ 3 * n := by omega
          by_cases hsZr : s + #Z ≤ r
          · have hcnt := card_balancedInc_superset (r := r) he₁ he₂ hdisj hZdisj hsZr
            rw [hcnt, Nat.cast_mul, hZcard]
            have hbin := choose_sdiff_le_two_mul_ratio_pow (s := s) hn1 hrn
              #(W \ trimEdge H bkt c) (by omega) (by omega)
            calc (oddBalCoeff s : ℝ) *
                  (((2 * n - 2 * s - #(W \ trimEdge H bkt c)).choose
                    (r - s - #(W \ trimEdge H bkt c)) : ℕ) : ℝ)
                ≤ (oddBalCoeff s : ℝ) *
                    (((2 * (r : ℝ)) / n) ^ #(W \ trimEdge H bkt c) *
                      (((2 * n - 2 * s).choose (r - s) : ℕ) : ℝ)) := by gcongr
              _ = ((2 * (r : ℝ)) / n) ^ #(W \ trimEdge H bkt c) * (oddBalMult n r s : ℝ) := by
                    unfold oddBalMult; rw [Nat.cast_mul]; ring
          · have hempty : univ.filter (fun S : OddKikuchiVert n r ↦
                IsBalancedInc s e₁ e₂ S.1 ∧ Z ⊆ S.1) = ∅ := by
              rw [eq_empty_iff_forall_notMem]
              intro S hS
              have hS' := (mem_filter.mp hS).2
              have hdisj_inter : Disjoint (S.1 ∩ (e₁ ∪ e₂)) Z :=
                hZdisj.symm.mono_left inter_subset_right
              have hsub_S : (S.1 ∩ (e₁ ∪ e₂)) ∪ Z ⊆ S.1 :=
                union_subset inter_subset_left hS'.2
              have hcard_le := card_le_card hsub_S
              rw [card_union_of_disjoint hdisj_inter,
                card_inter_union_of_isBalancedInc hdisj hS'.1, S.2] at hcard_le
              exact hsZr hcard_le
            rw [hempty, card_empty, Nat.cast_zero]
            positivity
  -- Step 3: group `(d, W)` by `W₀ = W ∩ trimEdge H bkt c ⊆ trimEdge H bkt c`
  have hgroup :
      (∑ d ∈ bkt.clauses, ∑ W ∈ (trimEdge H bkt d).powersetCard (s / 2),
        ((2 * (r : ℝ)) / n) ^ #(W \ trimEdge H bkt c) * (oddBalMult n r s : ℝ)) ≤
      ∑ W₀ ∈ (trimEdge H bkt c).powerset,
        if #W₀ ≤ s / 2 then
          (#(bkt.clauses.filter (fun d ↦ W₀ ⊆ trimEdge H bkt d)) : ℝ) *
            ((s.choose (s / 2 - #W₀) : ℝ) *
              (((2 * (r : ℝ)) / n) ^ (s / 2 - #W₀) * (oddBalMult n r s : ℝ)))
        else 0 := by
    have hsplit_d : ∀ d ∈ bkt.clauses,
        (∑ W ∈ (trimEdge H bkt d).powersetCard (s / 2),
          ((2 * (r : ℝ)) / n) ^ #(W \ trimEdge H bkt c) * (oddBalMult n r s : ℝ)) ≤
        ∑ W₀ ∈ (trimEdge H bkt c).powerset,
          if #W₀ ≤ s / 2 ∧ W₀ ⊆ trimEdge H bkt d then
            (s.choose (s / 2 - #W₀) : ℝ) *
              (((2 * (r : ℝ)) / n) ^ (s / 2 - #W₀) * (oddBalMult n r s : ℝ))
          else 0 := by
      intro d hd
      have hd_card : #(trimEdge H bkt d) = s :=
        card_trimEdge hcore (P.core_subset t ht1 htk bkt hbkt d hd)
      -- Partition `W ∈ (trimEdge d).powersetCard (s / 2)` by `W ∩ trimEdge c`
      have hfib :
          (∑ W ∈ (trimEdge H bkt d).powersetCard (s / 2),
            ((2 * (r : ℝ)) / n) ^ #(W \ trimEdge H bkt c) * (oddBalMult n r s : ℝ)) =
          ∑ W₀ ∈ (trimEdge H bkt c).powerset,
            ∑ W ∈ ((trimEdge H bkt d).powersetCard (s / 2)).filter
              (fun W ↦ W ∩ trimEdge H bkt c = W₀),
              ((2 * (r : ℝ)) / n) ^ #(W \ trimEdge H bkt c) * (oddBalMult n r s : ℝ) := by
        rw [← sum_fiberwise_of_maps_to (g := fun W : Finset (Fin n) ↦ W ∩ trimEdge H bkt c)]
        intro W _
        exact mem_powerset.mpr inter_subset_right
      rw [hfib]
      refine sum_le_sum fun W₀ hW₀ ↦ ?_
      by_cases hcond : #W₀ ≤ s / 2 ∧ W₀ ⊆ trimEdge H bkt d
      · rw [ite_eq_left hcond]
        have hterm_eq : ∀ W ∈ ((trimEdge H bkt d).powersetCard (s / 2)).filter
            (fun W ↦ W ∩ trimEdge H bkt c = W₀),
            ((2 * (r : ℝ)) / n) ^ #(W \ trimEdge H bkt c) * (oddBalMult n r s : ℝ) =
            ((2 * (r : ℝ)) / n) ^ (s / 2 - #W₀) * (oddBalMult n r s : ℝ) := by
          intro W hW
          have hW' := mem_filter.mp hW
          have hWcard := (mem_powersetCard.mp hW'.1).2
          have hsdiff : #(W \ trimEdge H bkt c) = s / 2 - #W₀ := by
            have := card_sdiff_add_card_inter W (trimEdge H bkt c)
            rw [hW'.2, hWcard] at this
            omega
          rw [hsdiff]
        rw [sum_congr rfl hterm_eq, sum_const, nsmul_eq_mul]
        gcongr
        -- Bound fiber cardinality by `s.choose (s / 2 - #W₀)` via `W ↦ W \ W₀`
        have hinj : Set.InjOn (fun W : Finset (Fin n) ↦ W \ W₀)
            ((((trimEdge H bkt d).powersetCard (s / 2)).filter
              (fun W ↦ W ∩ trimEdge H bkt c = W₀) : Finset (Finset (Fin n))) :
                Set (Finset (Fin n))) := by
          intro W₁ h1 W₂ h2 hEq
          have hW₀1 : W₀ ⊆ W₁ := (mem_filter.mp h1).2 ▸ inter_subset_left
          have hW₀2 : W₀ ⊆ W₂ := (mem_filter.mp h2).2 ▸ inter_subset_left
          dsimp only at hEq
          rw [← sdiff_union_of_subset hW₀1, ← sdiff_union_of_subset hW₀2, hEq]
        have hsub : (((trimEdge H bkt d).powersetCard (s / 2)).filter
            (fun W ↦ W ∩ trimEdge H bkt c = W₀)).image (fun W ↦ W \ W₀) ⊆
            (trimEdge H bkt d).powersetCard (s / 2 - #W₀) := by
          intro Y hY
          obtain ⟨W, hW, rfl⟩ := mem_image.mp hY
          have hW' := mem_filter.mp hW
          have hWsub := (mem_powersetCard.mp hW'.1).1
          have hWcard := (mem_powersetCard.mp hW'.1).2
          have hW₀W : W₀ ⊆ W := hW'.2 ▸ inter_subset_left
          exact mem_powersetCard.mpr ⟨sdiff_subset.trans hWsub, by
            rw [card_sdiff_of_subset hW₀W, hWcard]⟩
        have hcard_le :
            #(((trimEdge H bkt d).powersetCard (s / 2)).filter
              (fun W ↦ W ∩ trimEdge H bkt c = W₀)) ≤ s.choose (s / 2 - #W₀) := by
          calc _ = #((((trimEdge H bkt d).powersetCard (s / 2)).filter
                (fun W ↦ W ∩ trimEdge H bkt c = W₀)).image (fun W ↦ W \ W₀)) :=
                (card_image_of_injOn hinj).symm
            _ ≤ #((trimEdge H bkt d).powersetCard (s / 2 - #W₀)) := card_le_card hsub
            _ = s.choose (s / 2 - #W₀) := by rw [card_powersetCard, hd_card]
        exact_mod_cast hcard_le
      · rw [ite_eq_right hcond]
        have hempty : ((trimEdge H bkt d).powersetCard (s / 2)).filter
            (fun W ↦ W ∩ trimEdge H bkt c = W₀) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro W hW
          have hW' := mem_filter.mp hW
          have hWsub := (mem_powersetCard.mp hW'.1).1
          have hWcard := (mem_powersetCard.mp hW'.1).2
          have hW₀W : W₀ ⊆ W := hW'.2 ▸ inter_subset_left
          exact hcond ⟨(card_le_card hW₀W).trans_eq hWcard, hW₀W.trans hWsub⟩
        rw [hempty, sum_empty]
    calc _ ≤ ∑ d ∈ bkt.clauses, ∑ W₀ ∈ (trimEdge H bkt c).powerset,
              if #W₀ ≤ s / 2 ∧ W₀ ⊆ trimEdge H bkt d then
                (s.choose (s / 2 - #W₀) : ℝ) *
                  (((2 * (r : ℝ)) / n) ^ (s / 2 - #W₀) * (oddBalMult n r s : ℝ))
              else 0 := sum_le_sum fun d hd ↦ hsplit_d d hd
      _ = ∑ W₀ ∈ (trimEdge H bkt c).powerset, ∑ d ∈ bkt.clauses,
              if #W₀ ≤ s / 2 ∧ W₀ ⊆ trimEdge H bkt d then
                (s.choose (s / 2 - #W₀) : ℝ) *
                  (((2 * (r : ℝ)) / n) ^ (s / 2 - #W₀) * (oddBalMult n r s : ℝ))
              else 0 := sum_comm
      _ = _ := by
          refine sum_congr rfl fun W₀ _ ↦ ?_
          by_cases hle : #W₀ ≤ s / 2
          · rw [ite_eq_left hle]
            simp only [hle, true_and]
            rw [← sum_filter, sum_const, nsmul_eq_mul]
          · simp [hle]
  -- Step 4: apply `bucket_trimmed_regular` and `oddPeelThreshold_mul_ratio_pow_le`!
  have hfinal :
      (∑ W₀ ∈ (trimEdge H bkt c).powerset,
        if #W₀ ≤ s / 2 then
          (#(bkt.clauses.filter (fun d ↦ W₀ ⊆ trimEdge H bkt d)) : ℝ) *
            ((s.choose (s / 2 - #W₀) : ℝ) *
              (((2 * (r : ℝ)) / n) ^ (s / 2 - #W₀) * (oddBalMult n r s : ℝ)))
        else 0) ≤
      2 * (8 : ℝ) ^ s * (τ_base : ℝ) * (oddBalMult n r s : ℝ) := by
    have hper_W₀ : ∀ W₀ ∈ (trimEdge H bkt c).powerset,
        (if #W₀ ≤ s / 2 then
          (#(bkt.clauses.filter (fun d ↦ W₀ ⊆ trimEdge H bkt d)) : ℝ) *
            ((s.choose (s / 2 - #W₀) : ℝ) *
              (((2 * (r : ℝ)) / n) ^ (s / 2 - #W₀) * (oddBalMult n r s : ℝ)))
        else 0) ≤
        (4 : ℝ) ^ s * (2 * (τ_base : ℝ)) * (oddBalMult n r s : ℝ) := by
      intro W₀ hW₀
      by_cases hle : #W₀ ≤ s / 2
      · rw [ite_eq_left hle]
        have hW₀sub : W₀ ⊆ trimEdge H bkt c := mem_powerset.mp hW₀
        have hdisjCore : Disjoint bkt.core W₀ :=
          sdiff_disjoint.symm.mono_right hW₀sub
        have hdeg : (#(bkt.clauses.filter (fun d ↦ W₀ ⊆ trimEdge H bkt d)) : ℝ) ≤
            (oddPeelThreshold k n r τ_base (t + #W₀) : ℝ) := by
          exact_mod_cast P.bucket_trimmed_regular ht1 htk hbkt hdisjCore hle
        have hcancel := oddPeelThreshold_mul_ratio_pow_le (k := k) hτb hr hrn ht1 htk hle
        have h2pow : ((2 * (r : ℝ)) / n) ^ (s / 2 - #W₀) =
            (2 : ℝ) ^ (s / 2 - #W₀) * ((r : ℝ) / n) ^ (s / 2 - #W₀) := by
          rw [mul_div_assoc, mul_pow]
        have hch_le : (s.choose (s / 2 - #W₀) : ℝ) ≤ (2 : ℝ) ^ s := by
          exact_mod_cast Nat.choose_le_two_pow s (s / 2 - #W₀)
        have h2_le : (2 : ℝ) ^ (s / 2 - #W₀) ≤ (2 : ℝ) ^ s :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc (#(bkt.clauses.filter (fun d ↦ W₀ ⊆ trimEdge H bkt d)) : ℝ) *
              ((s.choose (s / 2 - #W₀) : ℝ) *
                (((2 * (r : ℝ)) / n) ^ (s / 2 - #W₀) * (oddBalMult n r s : ℝ)))
            ≤ (oddPeelThreshold k n r τ_base (t + #W₀) : ℝ) *
                ((s.choose (s / 2 - #W₀) : ℝ) *
                  (((2 * (r : ℝ)) / n) ^ (s / 2 - #W₀) * (oddBalMult n r s : ℝ))) := by gcongr
          _ = (s.choose (s / 2 - #W₀) : ℝ) * (2 : ℝ) ^ (s / 2 - #W₀) *
                ((oddPeelThreshold k n r τ_base (t + #W₀) : ℝ) *
                  ((r : ℝ) / n) ^ (s / 2 - #W₀)) * (oddBalMult n r s : ℝ) := by
                rw [h2pow]; ring
          _ ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ s * (2 * (τ_base : ℝ)) * (oddBalMult n r s : ℝ) := by
                gcongr
          _ = (4 : ℝ) ^ s * (2 * (τ_base : ℝ)) * (oddBalMult n r s : ℝ) := by
                rw [← mul_pow]; norm_num
      · rw [ite_eq_right hle]
        positivity
    calc _ ≤ ∑ _W₀ ∈ (trimEdge H bkt c).powerset,
              (4 : ℝ) ^ s * (2 * (τ_base : ℝ)) * (oddBalMult n r s : ℝ) :=
          sum_le_sum hper_W₀
      _ = ((2 : ℝ) ^ s) * ((4 : ℝ) ^ s * (2 * (τ_base : ℝ)) * (oddBalMult n r s : ℝ)) := by
          rw [sum_const, card_powerset,
            card_trimEdge hcore (P.core_subset t ht1 htk bkt hbkt c hc), nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
      _ = 2 * (8 : ℝ) ^ s * (τ_base : ℝ) * (oddBalMult n r s : ℝ) := by
          have h8 : (2 : ℝ) ^ s * (4 : ℝ) ^ s = (8 : ℝ) ^ s := by rw [← mul_pow]; norm_num
          rw [← h8]; ring
  exact (sum_le_sum hper_d).trans (hgroup.trans hfinal)

/-- Symmetric Markov sum bound on `bucketSideDeg2` across all balanced-incident vertices `S`. -/
theorem sum_bucketSideDeg2_le {k n m r τ_base t : ℕ}
    (hτb : 1 ≤ τ_base) (hr : 1 ≤ r) (hrn : r ≤ n) (h2kn : 2 * k ≤ n)
    (ht1 : 1 ≤ t) (htk : t ≤ k - 1)
    {H : UniformMultiHypergraph k n m}
    (P : OddPeelDecomp H (oddPeelThreshold k n r τ_base))
    {bkt : PeelBucket n m} (hbkt : bkt ∈ P.buckets t)
    {c c' : Fin m} (hc : c ∈ bkt.clauses) (hc' : c' ∈ bkt.clauses) :
    let s := k - t
    (∑ S : OddKikuchiVert n r with IsBalancedInc s (copy1Edge H bkt c) (copy2Edge H bkt c') S.1,
      (bucketSideDeg2 H bkt s S.1 : ℝ)) ≤
      2 * (8 : ℝ) ^ s * (τ_base : ℝ) * (oddBalMult n r s : ℝ) := by
  intro s
  -- Apply the involution `swap : (v, b) ↦ (v, !b)` on `Fin n × Bool`!
  let boolSwap : Bool ≃ Bool :=
    { toFun := (!·), invFun := (!·), left_inv := Bool.not_not, right_inv := Bool.not_not }
  let sw : (Fin n × Bool) ≃ (Fin n × Bool) :=
    Equiv.prodCongr (Equiv.refl (Fin n)) boolSwap
  let swV : OddKikuchiVert n r ≃ OddKikuchiVert n r :=
    { toFun := fun S ↦ ⟨S.1.map sw.toEmbedding, by rw [card_map, S.2]⟩
      invFun := fun S ↦ ⟨S.1.map sw.toEmbedding, by rw [card_map, S.2]⟩
      left_inv := fun S ↦ Subtype.ext <| by
        ext ⟨v, b⟩
        simp [sw, boolSwap]
      right_inv := fun S ↦ Subtype.ext <| by
        ext ⟨v, b⟩
        simp [sw, boolSwap] }
  have hsw_c1 : ∀ d : Fin m, (copy1Edge H bkt d).map sw.toEmbedding = copy2Edge H bkt d := by
    intro d
    ext ⟨v, b⟩
    simp [copy1Edge, copy2Edge, sw, boolSwap]
  have hsw_c2 : ∀ d : Fin m, (copy2Edge H bkt d).map sw.toEmbedding = copy1Edge H bkt d := by
    intro d
    ext ⟨v, b⟩
    simp [copy1Edge, copy2Edge, sw, boolSwap]
  have hsw_inter1 : ∀ (S : OddKikuchiVert n r) (d : Fin m),
      #((swV S).1 ∩ copy1Edge H bkt d) = #(S.1 ∩ copy2Edge H bkt d) := by
    intro S d
    have hmap : (S.1 ∩ copy2Edge H bkt d).map sw.toEmbedding =
        (swV S).1 ∩ copy1Edge H bkt d := by
      rw [map_inter, hsw_c2]
      rfl
    rw [← hmap, card_map]
  have hsw_inter2 : ∀ (S : OddKikuchiVert n r) (d : Fin m),
      #((swV S).1 ∩ copy2Edge H bkt d) = #(S.1 ∩ copy1Edge H bkt d) := by
    intro S d
    have hmap : (S.1 ∩ copy1Edge H bkt d).map sw.toEmbedding =
        (swV S).1 ∩ copy2Edge H bkt d := by
      rw [map_inter, hsw_c1]
      rfl
    rw [← hmap, card_map]
  have hsw_bal : ∀ S : OddKikuchiVert n r,
      IsBalancedInc s (copy1Edge H bkt c) (copy2Edge H bkt c') S.1 ↔
        IsBalancedInc s (copy1Edge H bkt c') (copy2Edge H bkt c) (swV S).1 := by
    intro S
    unfold IsBalancedInc
    rw [hsw_inter1, hsw_inter2]
    tauto
  have hsw_deg : ∀ S : OddKikuchiVert n r,
      bucketSideDeg2 H bkt s S.1 = bucketSideDeg1 H bkt s (swV S).1 := by
    intro S
    unfold bucketSideDeg1 bucketSideDeg2
    congr 1
    ext d
    simp [hsw_inter1]
  have heq :
      (∑ S : OddKikuchiVert n r with IsBalancedInc s (copy1Edge H bkt c) (copy2Edge H bkt c') S.1,
        (bucketSideDeg2 H bkt s S.1 : ℝ)) =
      ∑ S : OddKikuchiVert n r with IsBalancedInc s (copy1Edge H bkt c') (copy2Edge H bkt c) S.1,
        (bucketSideDeg1 H bkt s S.1 : ℝ) := by
    rw [sum_filter, sum_filter]
    refine Fintype.sum_equiv swV _ _ fun S ↦ ?_
    simp only [hsw_bal S, hsw_deg S]
  rw [heq]
  exact sum_bucketSideDeg1_le hτb hr hrn h2kn ht1 htk P hbkt hc' hc

/-- Canonical HKM23 degree cap `Δ = 32 * 8 ^ k * τ_base` on good odd-arity Kikuchi pairs. -/
def oddDegreeCap (k τ_base : ℕ) : ℕ :=
  32 * 8 ^ k * τ_base

/-- Formula for `oddDegreeCap`. -/
theorem oddDegreeCap_eq (k τ_base : ℕ) : oddDegreeCap k τ_base = 32 * 8 ^ k * τ_base := by
  rfl

/-- Predicate that a level-`r` vertex `S` is a **good** balanced-incident vertex for `(bkt, c, c')`
under degree cap `Δ`: both `S` and `T = symmDiff S (pairEdge c c')` have total bucket-side
degree `≤ Δ`. -/
def IsGoodOddVertex {k n m : ℕ} (H : UniformMultiHypergraph k n m) (bkt : PeelBucket n m)
    (s Δ : ℕ) (c c' : Fin m) (S : Finset (Fin n × Bool)) : Prop :=
  IsBalancedInc s (copy1Edge H bkt c) (copy2Edge H bkt c') S ∧
    let T := symmDiff S (pairEdge H bkt c c')
    bucketSideDeg1 H bkt s S + bucketSideDeg2 H bkt s S +
      bucketSideDeg1 H bkt s T + bucketSideDeg2 H bkt s T ≤ Δ

/-- A good odd vertex satisfies balanced incidence. -/
theorem IsGoodOddVertex.isBalancedInc {k n m s Δ : ℕ} {H : UniformMultiHypergraph k n m}
    {bkt : PeelBucket n m} {c c' : Fin m} {S : Finset (Fin n × Bool)}
    (h : IsGoodOddVertex H bkt s Δ c c' S) :
    IsBalancedInc s (copy1Edge H bkt c) (copy2Edge H bkt c') S :=
  h.1

/-- A good odd vertex has copy-1 bucket-side degree at most `Δ`. -/
theorem IsGoodOddVertex.bucketSideDeg1_le {k n m s Δ : ℕ} {H : UniformMultiHypergraph k n m}
    {bkt : PeelBucket n m} {c c' : Fin m} {S : Finset (Fin n × Bool)}
    (h : IsGoodOddVertex H bkt s Δ c c' S) : bucketSideDeg1 H bkt s S ≤ Δ := by
  have h2 := h.2
  dsimp only at h2
  omega

/-- A good odd vertex has copy-2 bucket-side degree at most `Δ`. -/
theorem IsGoodOddVertex.bucketSideDeg2_le {k n m s Δ : ℕ} {H : UniformMultiHypergraph k n m}
    {bkt : PeelBucket n m} {c c' : Fin m} {S : Finset (Fin n × Bool)}
    (h : IsGoodOddVertex H bkt s Δ c c' S) : bucketSideDeg2 H bkt s S ≤ Δ := by
  have h2 := h.2
  dsimp only at h2
  omega

/-- Symmetry of `IsGoodOddVertex` under `S ↦ symmDiff S (pairEdge H bkt c c')`. -/
theorem isGoodOddVertex_symmDiff {k n m t Δ : ℕ} {H : UniformMultiHypergraph k n m}
    {bkt : PeelBucket n m} {c c' : Fin m} {S : Finset (Fin n × Bool)}
    (hcore : #bkt.core = t) (hc : bkt.core ⊆ H.edges c) (hc' : bkt.core ⊆ H.edges c')
    (hgood : IsGoodOddVertex H bkt (k - t) Δ c c' S) :
    IsGoodOddVertex H bkt (k - t) Δ c c' (symmDiff S (pairEdge H bkt c c')) := by
  have he₁ : #(copy1Edge H bkt c) = k - t := by rw [card_copy1Edge, card_trimEdge hcore hc]
  have he₂ : #(copy2Edge H bkt c') = k - t := by rw [card_copy2Edge, card_trimEdge hcore hc']
  have hdisj := disjoint_copy1Edge_copy2Edge H bkt c c'
  refine ⟨isBalancedInc_symmDiff he₁ he₂ hdisj hgood.1, ?_⟩
  have hback : symmDiff (symmDiff S (pairEdge H bkt c c')) (pairEdge H bkt c c') = S :=
    symmDiff_symmDiff_cancel_right (pairEdge H bkt c c') S
  dsimp only
  rw [hback]
  have h2 := hgood.2
  dsimp only at h2
  omega

/-- **Markov Regularization Existence**: for every bucket `bkt` at level `t ∈ [1, k - 1]` and
every ordered pair `c, c' ∈ bkt.clauses`, there exists a symmetric subset
`E ⊆ OddKikuchiVert n r` of **exact** cardinality `oddGoodMult n r (k - t)` consisting solely
of good vertices for `(bkt, c, c')` with degree cap `oddDegreeCap k τ_base`. -/
theorem exists_goodPairSet {k n m r τ_base t : ℕ}
    (hτb : 1 ≤ τ_base) (hr : 1 ≤ r) (hrn : r ≤ n) (h2kn : 2 * k ≤ n)
    (ht1 : 1 ≤ t) (htk : t ≤ k - 1) (hsr : k - t ≤ r)
    {H : UniformMultiHypergraph k n m}
    (P : OddPeelDecomp H (oddPeelThreshold k n r τ_base))
    {bkt : PeelBucket n m} (hbkt : bkt ∈ P.buckets t)
    {c c' : Fin m} (hc : c ∈ bkt.clauses) (hc' : c' ∈ bkt.clauses) :
    let s := k - t
    ∃ E : Finset (OddKikuchiVert n r),
      #E = oddGoodMult n r s ∧
      (∀ S ∈ E, IsGoodOddVertex H bkt s (oddDegreeCap k τ_base) c c' S.1) ∧
      (∀ S ∈ E, ∀ T : OddKikuchiVert n r,
        T.1 = symmDiff S.1 (pairEdge H bkt c c') → T ∈ E) := by
  classical
  intro s
  let e₁ := copy1Edge H bkt c
  let e₂ := copy2Edge H bkt c'
  let Δ := oddDegreeCap k τ_base
  have hcore := P.core_card t ht1 htk bkt hbkt
  have hc_sub := P.core_subset t ht1 htk bkt hbkt c hc
  have hc'_sub := P.core_subset t ht1 htk bkt hbkt c' hc'
  have he₁ : #e₁ = s := by rw [card_copy1Edge, card_trimEdge hcore hc_sub]
  have he₂ : #e₂ = s := by rw [card_copy2Edge, card_trimEdge hcore hc'_sub]
  have hdisj := disjoint_copy1Edge_copy2Edge H bkt c c'
  have hs1 : 1 ≤ s := by omega
  let balSet : Finset (OddKikuchiVert n r) := univ.filter (fun S ↦ IsBalancedInc s e₁ e₂ S.1)
  have hbalCard : #balSet = oddBalMult n r s := card_balancedInc he₁ he₂ hdisj (by omega)
  let goodSet : Finset (OddKikuchiVert n r) :=
    univ.filter (fun S ↦ IsGoodOddVertex H bkt s Δ c c' S.1)
  let badSet : Finset (OddKikuchiVert n r) := balSet \ goodSet
  -- Involution `inv S = symmDiff S (pairEdge c c')` on `balSet`
  let inv : OddKikuchiVert n r → OddKikuchiVert n r := fun S ↦
    if h : IsBalancedInc s e₁ e₂ S.1 then
      ⟨symmDiff S.1 (pairEdge H bkt c c'),
        card_symmDiff_of_isBalancedInc S.2 he₁ he₂ hdisj h⟩
    else S
  have hinv_mem : ∀ S ∈ balSet, inv S ∈ balSet := by
    intro S hS
    have hbal : IsBalancedInc s e₁ e₂ S.1 := (mem_filter.mp hS).2
    simp only [inv, hbal, ↓reduceDIte, balSet, mem_filter, mem_univ, true_and]
    exact isBalancedInc_symmDiff he₁ he₂ hdisj hbal
  have hinv_inv : ∀ S ∈ balSet, inv (inv S) = S := by
    intro S hS
    have hbal : IsBalancedInc s e₁ e₂ S.1 := (mem_filter.mp hS).2
    have hbal' : IsBalancedInc s e₁ e₂ (symmDiff S.1 (pairEdge H bkt c c')) :=
      isBalancedInc_symmDiff he₁ he₂ hdisj hbal
    apply Subtype.ext
    simp only [inv, hbal, hbal', ↓reduceDIte, symmDiff_symmDiff_cancel_right]
  have hinv_ne : ∀ S ∈ balSet, inv S ≠ S := by
    intro S hS hEq
    have hbal : IsBalancedInc s e₁ e₂ S.1 := (mem_filter.mp hS).2
    have hval := congrArg Subtype.val hEq
    simp only [inv, hbal, ↓reduceDIte] at hval
    exact symmDiff_union_ne_self hs1 he₁ hval
  -- Total sum of `N1(S) + N2(S) + N1(T) + N2(T)` over `balSet` is `≤ 8 * 8 ^ s * τ_base * #balSet`
  have hsum1 := sum_bucketSideDeg1_le hτb hr hrn h2kn ht1 htk P hbkt hc hc'
  have hsum2 := sum_bucketSideDeg2_le hτb hr hrn h2kn ht1 htk P hbkt hc hc'
  have hsumT1 :
      (∑ S ∈ balSet, (bucketSideDeg1 H bkt s (symmDiff S.1 (pairEdge H bkt c c')) : ℝ)) =
      ∑ S ∈ balSet, (bucketSideDeg1 H bkt s S.1 : ℝ) := by
    refine sum_bij (fun S _ ↦ inv S) hinv_mem
      (fun S₁ h₁ S₂ h₂ hEq ↦ by rw [← hinv_inv S₁ h₁, ← hinv_inv S₂ h₂, hEq])
      (fun S hS ↦ ⟨inv S, hinv_mem S hS, hinv_inv S hS⟩) ?_
    intro S hS
    have hbal : IsBalancedInc s e₁ e₂ S.1 := (mem_filter.mp hS).2
    simp [inv, hbal]
  have hsumT2 :
      (∑ S ∈ balSet, (bucketSideDeg2 H bkt s (symmDiff S.1 (pairEdge H bkt c c')) : ℝ)) =
      ∑ S ∈ balSet, (bucketSideDeg2 H bkt s S.1 : ℝ) := by
    refine sum_bij (fun S _ ↦ inv S) hinv_mem
      (fun S₁ h₁ S₂ h₂ hEq ↦ by rw [← hinv_inv S₁ h₁, ← hinv_inv S₂ h₂, hEq])
      (fun S hS ↦ ⟨inv S, hinv_mem S hS, hinv_inv S hS⟩) ?_
    intro S hS
    have hbal : IsBalancedInc s e₁ e₂ S.1 := (mem_filter.mp hS).2
    simp [inv, hbal]
  have hbad_bound : (#badSet : ℝ) * (Δ : ℝ) ≤
      8 * (8 : ℝ) ^ s * (τ_base : ℝ) * (oddBalMult n r s : ℝ) := by
    have h1 : (#badSet : ℝ) * (Δ : ℝ) ≤
        ∑ S ∈ badSet, ((bucketSideDeg1 H bkt s S.1 + bucketSideDeg2 H bkt s S.1 +
          bucketSideDeg1 H bkt s (symmDiff S.1 (pairEdge H bkt c c')) +
          bucketSideDeg2 H bkt s (symmDiff S.1 (pairEdge H bkt c c')) : ℕ) : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun S hS ↦ ?_
      have hbal : IsBalancedInc s e₁ e₂ S.1 := (mem_filter.mp (mem_sdiff.mp hS).1).2
      have hng : ¬IsGoodOddVertex H bkt s Δ c c' S.1 := by
        intro hg
        exact (mem_sdiff.mp hS).2 (mem_filter.mpr ⟨mem_univ _, hg⟩)
      have hgt : Δ < bucketSideDeg1 H bkt s S.1 + bucketSideDeg2 H bkt s S.1 +
          bucketSideDeg1 H bkt s (symmDiff S.1 (pairEdge H bkt c c')) +
          bucketSideDeg2 H bkt s (symmDiff S.1 (pairEdge H bkt c c')) := by
        by_contra hle
        exact hng ⟨hbal, by dsimp only; omega⟩
      exact_mod_cast hgt.le
    have h2 :
        (∑ S ∈ badSet, ((bucketSideDeg1 H bkt s S.1 + bucketSideDeg2 H bkt s S.1 +
          bucketSideDeg1 H bkt s (symmDiff S.1 (pairEdge H bkt c c')) +
          bucketSideDeg2 H bkt s (symmDiff S.1 (pairEdge H bkt c c')) : ℕ) : ℝ)) ≤
        ∑ S ∈ balSet, ((bucketSideDeg1 H bkt s S.1 + bucketSideDeg2 H bkt s S.1 +
          bucketSideDeg1 H bkt s (symmDiff S.1 (pairEdge H bkt c c')) +
          bucketSideDeg2 H bkt s (symmDiff S.1 (pairEdge H bkt c c')) : ℕ) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ Nat.cast_nonneg _
    have h3 :
        (∑ S ∈ balSet, ((bucketSideDeg1 H bkt s S.1 + bucketSideDeg2 H bkt s S.1 +
          bucketSideDeg1 H bkt s (symmDiff S.1 (pairEdge H bkt c c')) +
          bucketSideDeg2 H bkt s (symmDiff S.1 (pairEdge H bkt c c')) : ℕ) : ℝ)) ≤
        8 * (8 : ℝ) ^ s * (τ_base : ℝ) * (oddBalMult n r s : ℝ) := by
      simp only [Nat.cast_add, sum_add_distrib]
      rw [hsumT1, hsumT2]
      linarith
    exact h1.trans (h2.trans h3)
  have hgood_sub : goodSet ⊆ balSet := fun S hS ↦
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2.1⟩
  have hgood_card_ge : oddGoodMult n r s ≤ #goodSet := by
    have h8le : (8 : ℝ) ^ s ≤ (8 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hΔ_pos : (0 : ℝ) < Δ := by
      unfold Δ oddDegreeCap
      have : (0 : ℝ) < τ_base := by exact_mod_cast hτb
      positivity
    have hbad4 : 4 * (#badSet : ℝ) ≤ (oddBalMult n r s : ℝ) := by
      have hΔ_eq : (Δ : ℝ) = 32 * (8 : ℝ) ^ k * (τ_base : ℝ) := by
        unfold Δ oddDegreeCap; push_cast; ring
      have hle' : (#badSet : ℝ) * (32 * (8 : ℝ) ^ k * (τ_base : ℝ)) ≤
          8 * (8 : ℝ) ^ k * (τ_base : ℝ) * (oddBalMult n r s : ℝ) := by
        calc (#badSet : ℝ) * (32 * (8 : ℝ) ^ k * (τ_base : ℝ))
            = (#badSet : ℝ) * (Δ : ℝ) := by rw [hΔ_eq]
          _ ≤ 8 * (8 : ℝ) ^ s * (τ_base : ℝ) * (oddBalMult n r s : ℝ) := hbad_bound
          _ ≤ 8 * (8 : ℝ) ^ k * (τ_base : ℝ) * (oddBalMult n r s : ℝ) := by gcongr
      have hfac_pos : (0 : ℝ) < 8 * (8 : ℝ) ^ k * (τ_base : ℝ) := by
        have : (0 : ℝ) < τ_base := by exact_mod_cast hτb
        positivity
      nlinarith
    have hbad_nat : 4 * #badSet ≤ oddBalMult n r s := by exact_mod_cast hbad4
    have hdiff : #badSet + #goodSet = oddBalMult n r s := by
      rw [← hbalCard, card_sdiff_add_card_eq_card hgood_sub]
    unfold oddGoodMult
    omega
  -- Split `goodSet` into halves using a linear order via `Fintype.equivFin`
  let ord : OddKikuchiVert n r ≃ Fin (Fintype.card (OddKikuchiVert n r)) := Fintype.equivFin _
  let halfGood : Finset (OddKikuchiVert n r) := goodSet.filter (fun S ↦ ord S < ord (inv S))
  have hinv_good : ∀ S ∈ goodSet, inv S ∈ goodSet := by
    intro S hS
    have hg := (mem_filter.mp hS).2
    have hbal : IsBalancedInc s e₁ e₂ S.1 := hg.1
    simp only [inv, hbal, ↓reduceDIte, goodSet, mem_filter, mem_univ, true_and]
    exact isGoodOddVertex_symmDiff hcore hc_sub hc'_sub hg
  have hdisj_half : Disjoint halfGood (halfGood.image inv) := by
    rw [disjoint_left]
    intro S h1 h2
    obtain ⟨T, hT, rfl⟩ := mem_image.mp h2
    have hTgood := (mem_filter.mp hT).1
    have hTlt := (mem_filter.mp hT).2
    have hSlt := (mem_filter.mp h1).2
    rw [hinv_inv T (hgood_sub hTgood)] at hSlt
    exact lt_asymm hTlt hSlt
  have hpart_good : halfGood ∪ halfGood.image inv = goodSet := by
    ext S
    simp only [mem_union, mem_image, halfGood, mem_filter]
    constructor
    · rintro (⟨hS, _⟩ | ⟨T, ⟨hT, _⟩, rfl⟩)
      · exact hS
      · exact hinv_good T hT
    · intro hS
      have hne : ord S ≠ ord (inv S) := fun h ↦ hinv_ne S (hgood_sub hS) (ord.injective h).symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hS, hlt⟩
      · refine Or.inr ⟨inv S, ⟨hinv_good S hS, ?_⟩, hinv_inv S (hgood_sub hS)⟩
        rwa [hinv_inv S (hgood_sub hS)]
  have hhalf_card : #goodSet = 2 * #halfGood := by
    rw [← hpart_good, card_union_of_disjoint hdisj_half]
    have hinj : Set.InjOn inv (halfGood : Set (OddKikuchiVert n r)) := by
      intro S₁ h₁ S₂ h₂ hEq
      have h1 := hgood_sub (mem_filter.mp h₁).1
      have h2 := hgood_sub (mem_filter.mp h₂).1
      rw [← hinv_inv S₁ h1, ← hinv_inv S₂ h2, hEq]
    rw [card_image_of_injOn hinj]
    omega
  have hpick_le : oddBalMult n r s / 4 ≤ #halfGood := by
    unfold oddGoodMult at hgood_card_ge
    omega
  obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq hpick_le
  let E : Finset (OddKikuchiVert n r) := A ∪ A.image inv
  have hA_good : ∀ S ∈ A, S ∈ goodSet := fun S hS ↦ (mem_filter.mp (hAsub hS)).1
  have hA_disj : Disjoint A (A.image inv) :=
    hdisj_half.mono hAsub (image_subset_image hAsub)
  have hA_inj : Set.InjOn inv (A : Set (OddKikuchiVert n r)) := fun S₁ h₁ S₂ h₂ hEq ↦ by
    rw [← hinv_inv S₁ (hgood_sub (hA_good S₁ h₁)),
        ← hinv_inv S₂ (hgood_sub (hA_good S₂ h₂)), hEq]
  refine ⟨E, ?_, ?_, ?_⟩
  · unfold E oddGoodMult
    rw [card_union_of_disjoint hA_disj, card_image_of_injOn hA_inj, hAcard]
    omega
  · intro S hS
    rcases mem_union.mp hS with hSA | hSimg
    · exact (mem_filter.mp (hA_good S hSA)).2
    · obtain ⟨T, hTA, rfl⟩ := mem_image.mp hSimg
      exact (mem_filter.mp (hinv_good T (hA_good T hTA))).2
  · intro S hS T hT
    have hSgood : S ∈ goodSet := by
      rcases mem_union.mp hS with hSA | hSimg
      · exact hA_good S hSA
      · obtain ⟨U, hUA, rfl⟩ := mem_image.mp hSimg
        exact hinv_good U (hA_good U hUA)
    have hTeq : T = inv S := by
      apply Subtype.ext
      have hbal : IsBalancedInc s e₁ e₂ S.1 := (mem_filter.mp hSgood).2.1
      simp only [inv, hbal, ↓reduceDIte, hT]
    rw [hTeq]
    rcases mem_union.mp hS with hSA | hSimg
    · exact mem_union_right _ (mem_image_of_mem inv hSA)
    · obtain ⟨U, hUA, rfl⟩ := mem_image.mp hSimg
      rw [hinv_inv U (hgood_sub (hA_good U hUA))]
      exact mem_union_left _ hUA

/-! ### Level-`t` Paired Kikuchi Matrix, Quadratic Form, and Guided-Walk Trace Bound -/

/-- A regularized level-`t` edge-pair assignment `E_{j, c, c'}` for all buckets `j` and distinct
clause pairs `c, c' ∈ bkt_j.clauses`. -/
structure OddLevelGoodPairs {k n m r : ℕ} (H : UniformMultiHypergraph k n m)
    (bs : List (PeelBucket n m)) (s Δ : ℕ) where
  /-- Every clause in every bucket has trimmed edge size `s`. -/
  trim_card : ∀ (j : Fin bs.length), ∀ c ∈ (bs.get j).clauses,
    #(trimEdge H (bs.get j) c) = s
  /-- Symmetric set of good level-`r` vertices assigned to `(j, c, c')`. -/
  pairs : Fin bs.length → Fin m → Fin m → Finset (OddKikuchiVert n r)
  /-- Exact multiplicity `oddGoodMult n r s` on every distinct pair within a bucket. -/
  card_eq : ∀ (j : Fin bs.length), ∀ c ∈ (bs.get j).clauses, ∀ c' ∈ (bs.get j).clauses.erase c,
    #(pairs j c c') = oddGoodMult n r s
  /-- Every assigned vertex is good with degree cap `Δ`. -/
  good : ∀ (j : Fin bs.length), ∀ c ∈ (bs.get j).clauses, ∀ c' ∈ (bs.get j).clauses.erase c,
    ∀ S ∈ pairs j c c', IsGoodOddVertex H (bs.get j) s Δ c c' S.1
  /-- Symmetry: `S ∈ pairs j c c'` implies `symmDiff S (pairEdge c c') ∈ pairs j c c'`. -/
  symm : ∀ (j : Fin bs.length), ∀ c ∈ (bs.get j).clauses, ∀ c' ∈ (bs.get j).clauses.erase c,
    ∀ S ∈ pairs j c c', ∀ T : OddKikuchiVert n r,
      T.1 = symmDiff S.1 (pairEdge H (bs.get j) c c') → T ∈ pairs j c c'

/-- Existence of `OddLevelGoodPairs` for every peeling level `t ∈ [1, k - 1]`. -/
theorem exists_oddLevelGoodPairs {k n m r τ_base t : ℕ}
    (hτb : 1 ≤ τ_base) (hr : 1 ≤ r) (hrn : r ≤ n) (h2kn : 2 * k ≤ n)
    (ht1 : 1 ≤ t) (htk : t ≤ k - 1) (hsr : k - t ≤ r)
    {H : UniformMultiHypergraph k n m}
    (P : OddPeelDecomp H (oddPeelThreshold k n r τ_base)) :
    Nonempty (OddLevelGoodPairs H (P.buckets t) (k - t) (oddDegreeCap k τ_base) (r := r)) := by
  classical
  have hex : ∀ (j : Fin (P.buckets t).length) (c c' : Fin m),
      ∃ E : Finset (OddKikuchiVert n r),
        (c ∈ ((P.buckets t).get j).clauses → c' ∈ ((P.buckets t).get j).clauses.erase c →
          #E = oddGoodMult n r (k - t) ∧
          (∀ S ∈ E, IsGoodOddVertex H ((P.buckets t).get j) (k - t)
            (oddDegreeCap k τ_base) c c' S.1) ∧
          (∀ S ∈ E, ∀ T : OddKikuchiVert n r,
            T.1 = symmDiff S.1 (pairEdge H ((P.buckets t).get j) c c') → T ∈ E)) := by
    intro j c c'
    by_cases hcc' : c ∈ ((P.buckets t).get j).clauses ∧ c' ∈ ((P.buckets t).get j).clauses.erase c
    · obtain ⟨E, hE⟩ := exists_goodPairSet hτb hr hrn h2kn ht1 htk hsr P
        (List.get_mem (P.buckets t) j) hcc'.1 (mem_of_mem_erase hcc'.2)
      exact ⟨E, fun _ _ ↦ hE⟩
    · exact ⟨∅, fun hc hc' ↦ absurd ⟨hc, hc'⟩ hcc'⟩
  refine ⟨⟨fun j c hc ↦
      card_trimEdge (P.core_card t ht1 htk _ (List.get_mem _ j))
        (P.core_subset t ht1 htk _ (List.get_mem _ j) c hc),
    fun j c c' ↦ Classical.choose (hex j c c'),
    fun j c hc c' hc' ↦ (Classical.choose_spec (hex j c c') hc hc').1,
    fun j c hc c' hc' ↦ (Classical.choose_spec (hex j c c') hc hc').2.1,
    fun j c hc c' hc' ↦ (Classical.choose_spec (hex j c c') hc hc').2.2⟩⟩

end Papers.arxiv_2507_22265
