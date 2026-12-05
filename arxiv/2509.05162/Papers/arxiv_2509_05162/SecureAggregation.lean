module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Bottoni, Giulio Zizzo, Stefano
   Braghin, Alberto Trombetta, "Verifiability and Privacy in Federated Learning through
   Context-Hiding Multi-Key Homomorphic Authenticators", arXiv:2509.05162,
   https://arxiv.org/abs/2509.05162. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Primitives.PRG.Defs
public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic

import Cslib.Crypto.Primitives.PRG.Basic
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Masking-Based Secure Aggregation (Section 3.1)

Formalizes the pairwise masking-based secure aggregation scheme used in Section 3.1
(`subsec:secure_aggregation`, `main.tex:135-152`) and Algorithm 1 (`algo:phases`,
`main.tex:193-261`) of Bottoni, Zizzo, Braghin, and Trombetta (`arXiv:2509.05162`).

## Main definitions

- `Papers.arxiv_2509_05162.pairwiseMask`: client `u`'s pairwise mask
  `∑_{v ∈ S, u < v} pad u v - ∑_{v ∈ S, v < u} pad u v`.
- `Papers.arxiv_2509_05162.maskUpdate`, `Papers.arxiv_2509_05162.unmaskAggregate`:
  the `Mask` and `Unmask` algorithms (`main.tex:148-149`), together with their matrix
  specializations `maskMatrix` and `unmaskMatrix` (`main.tex:212,231`).
- `Papers.arxiv_2509_05162.OrderedPair`: unordered active client pairs `{u, v} ⊆ S` with
  `u < v`, of cardinality `S.card.choose 2`.
- `Papers.arxiv_2509_05162.idealMaskedView`, `Papers.arxiv_2509_05162.simMaskView`:
  the real uniform-pad masked view and the aggregate-only hyperplane simulator.
- `Papers.arxiv_2509_05162.collusionView`: joint view of the aggregator together with a
  corrupted client coalition `C ⊆ S`.
- `Papers.arxiv_2509_05162.prgMaskedView`: masked updates with PRG-expanded pairwise pads
  built on `Cslib.Crypto.PRG.Generator`.

## Main results

- `Papers.arxiv_2509_05162.sum_pairwiseMask_eq_zero`: algebraic zero-sum cancellation
  `∑ u ∈ S, r_u = 0` (`main.tex:149`).
- `Papers.arxiv_2509_05162.unmaskAggregate_maskUpdate`: exact recovery of the aggregate
  `∑ u ∈ S, x_u` (`main.tex:149`).
- `Papers.arxiv_2509_05162.idealMaskedView_eq_simMaskView`: exact equality between the
  ideal masked view and the uniform distribution on the affine hyperplane of vectors summing
  to `∑ u ∈ S, x_u`.
- `Papers.arxiv_2509_05162.idealMaskedView_collusion_indist`: information-theoretic
  collusion resilience against any subset `C ⊆ S` (`main.tex:359`).
- `Papers.arxiv_2509_05162.prgMaskedView_advantage_le_sim`: hybrid-argument computational
  privacy bound `≤ (S.card.choose 2) * ε` under `Cslib.Crypto.PRG.Generator.Secure`.
-/

public section

namespace Papers.arxiv_2509_05162

open Cslib.Crypto Cslib.Crypto.PRG Cslib.Probability
open scoped NNReal ENNReal

section AlgebraicMasking

variable {Id G : Type*}

/-- Pairwise secure-aggregation mask for client `u` over active set `S` (`main.tex:148`):
`r_u = ∑_{v ∈ S, u < v} pad u v - ∑_{v ∈ S, v < u} pad u v`. -/
def pairwiseMask [LinearOrder Id] [AddCommGroup G] (S : Finset Id)
    (pad : Id → Id → G) (u : Id) : G :=
  (∑ v ∈ S.filter (fun v ↦ u < v), pad u v) -
    ∑ v ∈ S.filter (fun v ↦ v < u), pad u v

/-- The `Mask` algorithm (`main.tex:148`): adds client `u`'s pairwise mask to its local update. -/
def maskUpdate [LinearOrder Id] [AddCommGroup G] (S : Finset Id)
    (pad : Id → Id → G) (x : Id → G) (u : Id) : G :=
  x u + pairwiseMask S pad u

/-- The `Unmask` algorithm (`main.tex:149`): sums all masked updates across active clients `S`. -/
def unmaskAggregate [AddCommMonoid G] (S : Finset Id) (c : Id → G) : G :=
  ∑ u ∈ S, c u

/-- Matrix-valued masking for `X^(k) ∈ G^{d × m}` (Algorithm 1 Eq. (1), `main.tex:212`). -/
def maskMatrix [LinearOrder Id] [AddCommGroup G] {d m : ℕ} (S : Finset Id)
    (pad : Id → Id → Matrix (Fin d) (Fin m) G)
    (X : Id → Matrix (Fin d) (Fin m) G) (k : Id) : Matrix (Fin d) (Fin m) G :=
  maskUpdate S pad X k

/-- Matrix-valued unmasking (Algorithm 1 Eq. (3), `main.tex:231`). -/
def unmaskMatrix [AddCommMonoid G] {d m : ℕ} (S : Finset Id)
    (C : Id → Matrix (Fin d) (Fin m) G) : Matrix (Fin d) (Fin m) G :=
  unmaskAggregate S C

/-- `unmaskAggregate` equals the sum over `S`. -/
theorem unmaskAggregate_eq_sum [AddCommMonoid G] (S : Finset Id) (c : Id → G) :
    unmaskAggregate S c = ∑ u ∈ S, c u := by rfl

/-- `unmaskMatrix` equals the matrix sum over `S`. -/
theorem unmaskMatrix_eq_sum [AddCommMonoid G] {d m : ℕ} (S : Finset Id)
    (C : Id → Matrix (Fin d) (Fin m) G) :
    unmaskMatrix S C = ∑ k ∈ S, C k := by rfl

/-- Pairwise masks sum to zero across the active client set `S` whenever the pairwise pads are
symmetric (`pad u v = pad v u` on `S`), proving `∑_{u ∈ S} r_u = 0` (`main.tex:149`). -/
theorem sum_pairwiseMask_eq_zero [LinearOrder Id] [AddCommGroup G] (S : Finset Id)
    (pad : Id → Id → G) (hsymm : ∀ u ∈ S, ∀ v ∈ S, pad u v = pad v u) :
    ∑ u ∈ S, pairwiseMask S pad u = 0 := by
  simp only [pairwiseMask, Finset.sum_sub_distrib]
  have hswap :
      ∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ u < v), pad u v =
        ∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ v < u), pad u v := by
    calc
      ∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ u < v), pad u v
          = ∑ u ∈ S, ∑ v ∈ S, if u < v then pad u v else 0 := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.sum_filter]
      _ = ∑ v ∈ S, ∑ u ∈ S, if u < v then pad u v else 0 := Finset.sum_comm
      _ = ∑ v ∈ S, ∑ u ∈ S, if u < v then pad v u else 0 := by
            refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun u hu ↦ ?_
            split_ifs
            · exact hsymm u hu v hv
            · rfl
      _ = ∑ v ∈ S, ∑ u ∈ S.filter (fun u ↦ u < v), pad v u := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.sum_filter]
  rw [hswap, sub_self]

/-- Unmasking masked updates recovers the exact aggregate `∑ u ∈ S, x u` (`main.tex:149`). -/
theorem unmaskAggregate_maskUpdate [LinearOrder Id] [AddCommGroup G] (S : Finset Id)
    (pad : Id → Id → G) (hsymm : ∀ u ∈ S, ∀ v ∈ S, pad u v = pad v u) (x : Id → G) :
    unmaskAggregate S (maskUpdate S pad x) = ∑ u ∈ S, x u := by
  simp only [unmaskAggregate, maskUpdate, Finset.sum_add_distrib,
    sum_pairwiseMask_eq_zero S pad hsymm, add_zero]

/-- Matrix unmasking recovers the exact aggregate matrix `∑ k ∈ S, X k`. -/
theorem unmaskMatrix_maskMatrix [LinearOrder Id] [AddCommGroup G] {d m : ℕ} (S : Finset Id)
    (pad : Id → Id → Matrix (Fin d) (Fin m) G)
    (hsymm : ∀ u ∈ S, ∀ v ∈ S, pad u v = pad v u)
    (X : Id → Matrix (Fin d) (Fin m) G) :
    unmaskMatrix S (maskMatrix S pad X) = ∑ k ∈ S, X k :=
  unmaskAggregate_maskUpdate S pad hsymm X

/-- Entry-wise recovery for matrix unmasking (`main.tex:231,316`). -/
theorem unmaskMatrix_maskMatrix_entry [LinearOrder Id] [AddCommGroup G] {d m : ℕ}
    (S : Finset Id) (pad : Id → Id → Matrix (Fin d) (Fin m) G)
    (hsymm : ∀ u ∈ S, ∀ v ∈ S, pad u v = pad v u)
    (X : Id → Matrix (Fin d) (Fin m) G) (i : Fin d) (j : Fin m) :
    unmaskMatrix S (maskMatrix S pad X) i j = ∑ k ∈ S, X k i j := by
  rw [unmaskMatrix_maskMatrix S pad hsymm X, Matrix.sum_apply]

/-- Column-wise recovery for matrix unmasking (`main.tex:231,237`). -/
theorem unmaskMatrix_maskMatrix_col [LinearOrder Id] [AddCommGroup G] {d m : ℕ}
    (S : Finset Id) (pad : Id → Id → Matrix (Fin d) (Fin m) G)
    (hsymm : ∀ u ∈ S, ∀ v ∈ S, pad u v = pad v u)
    (X : Id → Matrix (Fin d) (Fin m) G) (j : Fin m) :
    (fun i ↦ unmaskMatrix S (maskMatrix S pad X) i j) = fun i ↦ ∑ k ∈ S, X k i j := by
  funext i
  exact unmaskMatrix_maskMatrix_entry S pad hsymm X i j

end AlgebraicMasking

section OrderedPairs

variable {Id : Type*} [LinearOrder Id]

/-- Strictly ordered pair `(fst, snd)` of distinct active clients in `S` with `fst < snd`. -/
@[ext]
structure OrderedPair (S : Finset Id) where
  /-- Smaller client identity in the pair. -/
  fst : S
  /-- Larger client identity in the pair. -/
  snd : S
  /-- Strict ordering ensuring each unordered pair is represented once. -/
  lt : fst.1 < snd.1

instance instDecidableEqOrderedPair (S : Finset Id) : DecidableEq (OrderedPair S) := by
  intro a b
  cases a with | mk a1 a2 ha =>
  cases b with | mk b1 b2 hb =>
  by_cases h1 : a1 = b1
  · by_cases h2 : a2 = b2
    · subst h1; subst h2; exact isTrue rfl
    · exact isFalse (fun h ↦ h2 (congrArg OrderedPair.snd h))
  · exact isFalse (fun h ↦ h1 (congrArg OrderedPair.fst h))

/-- Equivalence between `OrderedPair S` and the off-diagonal upper triangle of `S ×ˢ S`. -/
def orderedPairEquivFilter (S : Finset Id) :
    OrderedPair S ≃ { p : Id × Id // p ∈ (S ×ˢ S).filter (fun p ↦ p.1 < p.2) } where
  toFun p := ⟨(p.fst.1, p.snd.1), by
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨p.fst.2, p.snd.2⟩, p.lt⟩⟩
  invFun q :=
    have hq := Finset.mem_filter.mp q.2
    have hprod := Finset.mem_product.mp hq.1
    ⟨⟨q.1.1, hprod.1⟩, ⟨q.1.2, hprod.2⟩, hq.2⟩
  left_inv p := by ext <;> rfl
  right_inv q := by ext <;> rfl

noncomputable instance instFintypeOrderedPair (S : Finset Id) : Fintype (OrderedPair S) :=
  Fintype.ofEquiv _ (orderedPairEquivFilter S).symm

/-- The number of strictly ordered pairs of active clients in `S` is `S.card.choose 2`. -/
theorem card_orderedPair (S : Finset Id) :
    Fintype.card (OrderedPair S) = S.card.choose 2 := by
  rw [Fintype.card_congr (orderedPairEquivFilter S), Fintype.card_coe]
  have hsym : ((S ×ˢ S).filter (fun p ↦ p.1 < p.2)).card = (S.powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (ne_of_lt hp.2)⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp.1.1
      · rw [Finset.mem_singleton.mp hx]; exact hp.1.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset Id) := heq ▸ Finset.mem_insert_self _ _
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset Id) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) (ne_of_lt hp₁.2)
      · exact Prod.ext h1 h2
      · exfalso
        have hlt : p₁.1 < p₁.1 := by
          calc
            p₁.1 < p₁.2 := hp₁.2
            _ = p₂.1 := h2
            _ < p₂.2 := hp₂.2
            _ = p₁.1 := h1.symm
        exact lt_irrefl _ hlt
      · exact absurd (h1.trans h2.symm) (ne_of_lt hp₁.2)
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht.2
      have ha : a ∈ S := ht.1 (Finset.mem_insert_self _ _)
      have hb : b ∈ S := ht.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [ha, hb, hlt], rfl⟩
      · exact ⟨(b, a), by simp [ha, hb, hgt], Finset.pair_comm b a⟩
  rw [hsym, Finset.card_powersetCard]

/-- Symmetric extension of a pairwise pad assignment `k : OrderedPair S → G` to `Id → Id → G`. -/
def symmPad {G : Type*} [Zero G] (S : Finset Id) (k : OrderedPair S → G) (u v : Id) : G :=
  if hu : u ∈ S then
    if hv : v ∈ S then
      if huv : u < v then k ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩
      else if hvu : v < u then k ⟨⟨v, hv⟩, ⟨u, hu⟩, hvu⟩
      else 0
    else 0
  else 0

/-- `symmPad` is symmetric in its two client arguments. -/
theorem symmPad_symm {G : Type*} [Zero G] (S : Finset Id) (k : OrderedPair S → G) (u v : Id) :
    symmPad S k u v = symmPad S k v u := by
  simp only [symmPad]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · rcases lt_trichotomy u v with hlt | rfl | hgt
    · have hnot : ¬ v < u := not_lt.mpr (le_of_lt hlt)
      simp [hu, hv, hlt, hnot]
    · simp [hu]
    · have hnot : ¬ u < v := not_lt.mpr (le_of_lt hgt)
      simp [hu, hv, hgt, hnot]
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

/-- `symmPad` evaluates to `k p` on any strictly ordered pair `p`. -/
theorem symmPad_of_lt {G : Type*} [Zero G] (S : Finset Id) (k : OrderedPair S → G)
    {u v : Id} (hu : u ∈ S) (hv : v ∈ S) (huv : u < v) :
    symmPad S k u v = k ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩ := by
  simp [symmPad, hu, hv, huv]

/-- `symmPad` evaluates to `k ⟨v, u, hvu⟩` when `v < u`. -/
theorem symmPad_of_gt {G : Type*} [Zero G] (S : Finset Id) (k : OrderedPair S → G)
    {u v : Id} (hu : u ∈ S) (hv : v ∈ S) (hvu : v < u) :
    symmPad S k u v = k ⟨⟨v, hv⟩, ⟨u, hu⟩, hvu⟩ := by
  have hnot : ¬ u < v := not_lt.mpr (le_of_lt hvu)
  simp [symmPad, hu, hv, hnot, hvu]

/-- Zero-sum cancellation specialized to `symmPad`. -/
theorem sum_pairwiseMask_symmPad_eq_zero {G : Type*} [AddCommGroup G] (S : Finset Id)
    (k : OrderedPair S → G) :
    ∑ u ∈ S, pairwiseMask S (symmPad S k) u = 0 :=
  sum_pairwiseMask_eq_zero S (symmPad S k) (fun u _ v _ ↦ symmPad_symm S k u v)

/-- Unmasking correctness specialized to `symmPad`. -/
theorem unmaskAggregate_symmPad {G : Type*} [AddCommGroup G] (S : Finset Id)
    (k : OrderedPair S → G) (x : Id → G) :
    unmaskAggregate S (maskUpdate S (symmPad S k) x) = ∑ u ∈ S, x u :=
  unmaskAggregate_maskUpdate S (symmPad S k) (fun u _ v _ ↦ symmPad_symm S k u v) x

/-- Sum over subtype `S` of masked updates equals the aggregate sum `∑ u ∈ S, x u`. -/
theorem sum_subtype_maskUpdate_symmPad {G : Type*} [AddCommGroup G] (S : Finset Id)
    (k : OrderedPair S → G) (x : Id → G) :
    ∑ u : S, maskUpdate S (symmPad S k) x u.1 = ∑ u ∈ S, x u := by
  rw [Finset.univ_eq_attach, Finset.sum_attach S (fun u ↦ maskUpdate S (symmPad S k) x u)]
  exact unmaskAggregate_symmPad S k x

end OrderedPairs

section InformationTheoreticPrivacy

variable {Id G : Type*} [LinearOrder Id]

/-- Non-minimum active clients relative to `u₀ = S.min' hS`. -/
private abbrev NonRoot (S : Finset Id) (hS : S.Nonempty) :=
  { v : S // v ≠ ⟨S.min' hS, S.min'_mem hS⟩ }

/-- Pairs not incident to `u₀ = S.min' hS`. -/
private abbrev NonStarPair (S : Finset Id) (hS : S.Nonempty) :=
  { p : OrderedPair S // p.fst ≠ ⟨S.min' hS, S.min'_mem hS⟩ }

private def splitOrderedPair (S : Finset Id) (hS : S.Nonempty) :
    OrderedPair S ≃ NonRoot S hS ⊕ NonStarPair S hS where
  toFun p :=
    if h : p.fst = ⟨S.min' hS, S.min'_mem hS⟩ then
      Sum.inl ⟨p.snd, fun hs ↦ ne_of_lt p.lt (congrArg Subtype.val (h.trans hs.symm))⟩
    else
      Sum.inr ⟨p, h⟩
  invFun s := match s with
    | Sum.inl v =>
      ⟨⟨S.min' hS, S.min'_mem hS⟩, v.1, lt_of_le_of_ne (S.min'_le v.1.1 v.1.2)
        (fun h ↦ v.2 (Subtype.ext h.symm))⟩
    | Sum.inr p => p.1
  left_inv p := by
    by_cases h : p.fst = ⟨S.min' hS, S.min'_mem hS⟩
    · simp only [h, ↓reduceDIte]
      ext
      · exact congrArg Subtype.val h.symm
      · rfl
    · simp [h]
  right_inv s := by
    cases s with
    | inl v => simp
    | inr p => simp [p.2]

/-- Merge star pads and non-star pads into a full pad function on `OrderedPair S`. -/
private def mergeStarNonStar (S : Finset Id) (hS : S.Nonempty)
    (kStar : NonRoot S hS → G) (kNonStar : NonStarPair S hS → G) : OrderedPair S → G :=
  fun p ↦ Sum.elim kStar kNonStar (splitOrderedPair S hS p)

private def equivPiStarNonStar (S : Finset Id) (hS : S.Nonempty) :
    (OrderedPair S → G) ≃ (NonRoot S hS → G) × (NonStarPair S hS → G) where
  toFun k := (fun v ↦ k ((splitOrderedPair S hS).symm (Sum.inl v)),
    fun p ↦ k ((splitOrderedPair S hS).symm (Sum.inr p)))
  invFun fg := mergeStarNonStar S hS fg.1 fg.2
  left_inv k := by
    funext p
    simp only [mergeStarNonStar]
    cases h : splitOrderedPair S hS p with
    | inl v =>
      have hp : (splitOrderedPair S hS).symm (Sum.inl v) = p := by
        rw [← h]; exact (splitOrderedPair S hS).symm_apply_apply p
      simp [hp]
    | inr q =>
      have hp : (splitOrderedPair S hS).symm (Sum.inr q) = p := by
        rw [← h]; exact (splitOrderedPair S hS).symm_apply_apply p
      simp [hp]
  right_inv fg := by
    cases fg with | mk f g =>
    ext v
    · simp [mergeStarNonStar]
    · simp [mergeStarNonStar]

/-- Pairwise edges touching a corrupted client coalition `C`. -/
abbrev CorruptPair (S C : Finset Id) :=
  { p : OrderedPair S // p.fst.1 ∈ C ∨ p.snd.1 ∈ C }

private def splitCollusionPair (S C : Finset Id) :
    OrderedPair S ≃ OrderedPair (S \ C) ⊕ CorruptPair S C where
  toFun p :=
    if h : p.fst.1 ∈ C ∨ p.snd.1 ∈ C then
      Sum.inr ⟨p, h⟩
    else
      have hnot := not_or.mp h
      Sum.inl ⟨⟨p.fst.1, Finset.mem_sdiff.mpr ⟨p.fst.2, hnot.1⟩⟩,
        ⟨p.snd.1, Finset.mem_sdiff.mpr ⟨p.snd.2, hnot.2⟩⟩, p.lt⟩
  invFun s := match s with
    | Sum.inl q =>
      ⟨⟨q.fst.1, (Finset.mem_sdiff.mp q.fst.2).1⟩,
        ⟨q.snd.1, (Finset.mem_sdiff.mp q.snd.2).1⟩, q.lt⟩
    | Sum.inr p => p.1
  left_inv p := by
    by_cases h : p.fst.1 ∈ C ∨ p.snd.1 ∈ C
    · simp [h]
    · simp [h]
  right_inv s := by
    cases s with
    | inl q =>
      have h1 : q.fst.1 ∉ C := (Finset.mem_sdiff.mp q.fst.2).2
      have h2 : q.snd.1 ∉ C := (Finset.mem_sdiff.mp q.snd.2).2
      have hnot : ¬ (q.fst.1 ∈ C ∨ q.snd.1 ∈ C) := by tauto
      simp [hnot]
    | inr p => simp [p.2]

private def mergeCollusion (S C : Finset Id)
    (kH : OrderedPair (S \ C) → G) (kC : CorruptPair S C → G) : OrderedPair S → G :=
  fun p ↦ Sum.elim kH kC (splitCollusionPair S C p)

private def equivPiCollusion (S C : Finset Id) :
    (OrderedPair S → G) ≃ (OrderedPair (S \ C) → G) × (CorruptPair S C → G) where
  toFun k := (fun q ↦ k ((splitCollusionPair S C).symm (Sum.inl q)),
    fun p ↦ k ((splitCollusionPair S C).symm (Sum.inr p)))
  invFun fg := mergeCollusion S C fg.1 fg.2
  left_inv k := by
    funext p
    simp only [mergeCollusion]
    cases h : splitCollusionPair S C p with
    | inl q =>
      have hp : (splitCollusionPair S C).symm (Sum.inl q) = p := by
        rw [← h]; exact (splitCollusionPair S C).symm_apply_apply p
      simp [hp]
    | inr r =>
      have hp : (splitCollusionPair S C).symm (Sum.inr r) = p := by
        rw [← h]; exact (splitCollusionPair S C).symm_apply_apply p
      simp [hp]
  right_inv fg := by
    cases fg with | mk f g =>
    ext p <;> simp [mergeCollusion]

section AddCommGroupHelpers

variable [AddCommGroup G]

/-- Decompose `maskUpdate` at a non-root client `v` as a fixed non-star term minus `kStar v`. -/
private lemma maskUpdate_merge_nonRoot (S : Finset Id) (hS : S.Nonempty)
    (kStar : NonRoot S hS → G) (kNonStar : NonStarPair S hS → G) (x : Id → G)
    (v : NonRoot S hS) :
    maskUpdate S (symmPad S (mergeStarNonStar S hS kStar kNonStar)) x v.1.1 =
      (maskUpdate S (symmPad S (mergeStarNonStar S hS 0 kNonStar)) x v.1.1) - kStar v := by
  classical
  let u₀ : S := ⟨S.min' hS, S.min'_mem hS⟩
  have hu₀_lt : u₀.1 < v.1.1 :=
    lt_of_le_of_ne (S.min'_le v.1.1 v.1.2) (fun h ↦ v.2 (Subtype.ext h.symm))
  have hgt_eq :
      ∑ w ∈ S.filter (fun w ↦ v.1.1 < w),
          symmPad S (mergeStarNonStar S hS kStar kNonStar) v.1.1 w =
        ∑ w ∈ S.filter (fun w ↦ v.1.1 < w),
          symmPad S (mergeStarNonStar S hS 0 kNonStar) v.1.1 w := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwS : w ∈ S := (Finset.mem_filter.mp hw).1
    have hlt : v.1.1 < w := (Finset.mem_filter.mp hw).2
    rw [symmPad_of_lt S _ v.1.2 hwS hlt, symmPad_of_lt S _ v.1.2 hwS hlt]
    simp [mergeStarNonStar, splitOrderedPair, v.2]
  have hu₀_mem : u₀.1 ∈ S.filter (fun w ↦ w < v.1.1) :=
    Finset.mem_filter.mpr ⟨u₀.2, hu₀_lt⟩
  have hlt_split (f : NonRoot S hS → G) :
      ∑ w ∈ S.filter (fun w ↦ w < v.1.1),
          symmPad S (mergeStarNonStar S hS f kNonStar) v.1.1 w =
        f v + ∑ w ∈ (S.filter (fun w ↦ w < v.1.1)).erase u₀.1,
          symmPad S (mergeStarNonStar S hS f kNonStar) v.1.1 w := by
    rw [← Finset.add_sum_erase _ _ hu₀_mem]
    congr 1
    rw [symmPad_of_gt S _ v.1.2 u₀.2 hu₀_lt]
    simp [mergeStarNonStar, splitOrderedPair, u₀]
  have herase_eq :
      ∑ w ∈ (S.filter (fun w ↦ w < v.1.1)).erase u₀.1,
          symmPad S (mergeStarNonStar S hS kStar kNonStar) v.1.1 w =
        ∑ w ∈ (S.filter (fun w ↦ w < v.1.1)).erase u₀.1,
          symmPad S (mergeStarNonStar S hS 0 kNonStar) v.1.1 w := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hne : w ≠ u₀.1 := (Finset.mem_erase.mp hw).1
    have hwF := Finset.mem_filter.mp (Finset.mem_erase.mp hw).2
    rw [symmPad_of_gt S _ v.1.2 hwF.1 hwF.2, symmPad_of_gt S _ v.1.2 hwF.1 hwF.2]
    have hneS : (⟨w, hwF.1⟩ : S) ≠ u₀ := fun h ↦ hne (congrArg Subtype.val h)
    simp [mergeStarNonStar, splitOrderedPair, u₀, hneS]
  simp only [maskUpdate, pairwiseMask, hgt_eq, hlt_split, herase_eq, Pi.zero_apply, zero_add]
  abel

/-- Contribution of pads touching `C` to client `u`'s mask. -/
private def corruptMaskShift (S C : Finset Id) (kC : CorruptPair S C → G) (u : Id) : G :=
  pairwiseMask S (symmPad S (mergeCollusion S C 0 kC)) u

private lemma pairwiseMask_mergeCollusion_corrupt (S C : Finset Id)
    (kH : OrderedPair (S \ C) → G) (kC : CorruptPair S C → G) {u : Id} (huS : u ∈ S)
    (huC : u ∈ C) :
    pairwiseMask S (symmPad S (mergeCollusion S C kH kC)) u = corruptMaskShift S C kC u := by
  simp only [corruptMaskShift, pairwiseMask]
  congr 1
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvF := Finset.mem_filter.mp hv
    rw [symmPad_of_lt S _ huS hvF.1 hvF.2, symmPad_of_lt S _ huS hvF.1 hvF.2]
    have hmem : u ∈ C ∨ v ∈ C := Or.inl huC
    simp [mergeCollusion, splitCollusionPair, hmem]
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvF := Finset.mem_filter.mp hv
    rw [symmPad_of_gt S _ huS hvF.1 hvF.2, symmPad_of_gt S _ huS hvF.1 hvF.2]
    have hmem : v ∈ C ∨ u ∈ C := Or.inr huC
    simp [mergeCollusion, splitCollusionPair, hmem]

private lemma pairwiseMask_mergeCollusion_honest (S C : Finset Id)
    (kH : OrderedPair (S \ C) → G) (kC : CorruptPair S C → G) {u : Id} (huS : u ∈ S)
    (huNotC : u ∉ C) :
    pairwiseMask S (symmPad S (mergeCollusion S C kH kC)) u =
      corruptMaskShift S C kC u + pairwiseMask (S \ C) (symmPad (S \ C) kH) u := by
  classical
  have huH : u ∈ S \ C := Finset.mem_sdiff.mpr ⟨huS, huNotC⟩
  have hgt :
      ∑ v ∈ S.filter (fun v ↦ u < v),
          symmPad S (mergeCollusion S C kH kC) u v =
        ∑ v ∈ S.filter (fun v ↦ u < v),
          symmPad S (mergeCollusion S C 0 kC) u v +
        ∑ v ∈ (S \ C).filter (fun v ↦ u < v), symmPad (S \ C) kH u v := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (S.filter (fun v ↦ u < v))
      (fun v ↦ v ∈ C) (fun v ↦ symmPad S (mergeCollusion S C kH kC) u v)).symm
    have hpart0 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun v ↦ u < v))
      (fun v ↦ v ∈ C) (fun v ↦ symmPad S (mergeCollusion S C 0 kC) u v)).symm
    rw [hpart, hpart0]
    have hCeq :
        ∑ v ∈ (S.filter (fun v ↦ u < v)).filter (fun v ↦ v ∈ C),
            symmPad S (mergeCollusion S C kH kC) u v =
          ∑ v ∈ (S.filter (fun v ↦ u < v)).filter (fun v ↦ v ∈ C),
            symmPad S (mergeCollusion S C 0 kC) u v := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv1 := Finset.mem_filter.mp hv
      have hv2 := Finset.mem_filter.mp hv1.1
      rw [symmPad_of_lt S _ huS hv2.1 hv2.2, symmPad_of_lt S _ huS hv2.1 hv2.2]
      have hmem : u ∈ C ∨ v ∈ C := Or.inr hv1.2
      simp [mergeCollusion, splitCollusionPair, hmem]
    have hH0 :
        ∑ v ∈ (S.filter (fun v ↦ u < v)).filter (fun v ↦ v ∉ C),
            symmPad S (mergeCollusion S C 0 kC) u v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv1 := Finset.mem_filter.mp hv
      have hv2 := Finset.mem_filter.mp hv1.1
      rw [symmPad_of_lt S _ huS hv2.1 hv2.2]
      have hnot : ¬ (u ∈ C ∨ v ∈ C) := by tauto
      simp [mergeCollusion, splitCollusionPair, hnot]
    have hHeq :
        ∑ v ∈ (S.filter (fun v ↦ u < v)).filter (fun v ↦ v ∉ C),
            symmPad S (mergeCollusion S C kH kC) u v =
          ∑ v ∈ (S \ C).filter (fun v ↦ u < v), symmPad (S \ C) kH u v := by
      have hset : (S.filter (fun v ↦ u < v)).filter (fun v ↦ v ∉ C) =
          (S \ C).filter (fun v ↦ u < v) := by
        ext v; simp [Finset.mem_sdiff]; tauto
      rw [hset]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv1 := Finset.mem_filter.mp hv
      have hvS : v ∈ S := (Finset.mem_sdiff.mp hv1.1).1
      have hvNotC : v ∉ C := (Finset.mem_sdiff.mp hv1.1).2
      rw [symmPad_of_lt S _ huS hvS hv1.2, symmPad_of_lt (S \ C) _ huH hv1.1 hv1.2]
      have hnot : ¬ (u ∈ C ∨ v ∈ C) := by tauto
      simp [mergeCollusion, splitCollusionPair, hnot]
    rw [hCeq, hH0, add_zero, hHeq]
  have hlt :
      ∑ v ∈ S.filter (fun v ↦ v < u),
          symmPad S (mergeCollusion S C kH kC) u v =
        ∑ v ∈ S.filter (fun v ↦ v < u),
          symmPad S (mergeCollusion S C 0 kC) u v +
        ∑ v ∈ (S \ C).filter (fun v ↦ v < u), symmPad (S \ C) kH u v := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (S.filter (fun v ↦ v < u))
      (fun v ↦ v ∈ C) (fun v ↦ symmPad S (mergeCollusion S C kH kC) u v)).symm
    have hpart0 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun v ↦ v < u))
      (fun v ↦ v ∈ C) (fun v ↦ symmPad S (mergeCollusion S C 0 kC) u v)).symm
    rw [hpart, hpart0]
    have hCeq :
        ∑ v ∈ (S.filter (fun v ↦ v < u)).filter (fun v ↦ v ∈ C),
            symmPad S (mergeCollusion S C kH kC) u v =
          ∑ v ∈ (S.filter (fun v ↦ v < u)).filter (fun v ↦ v ∈ C),
            symmPad S (mergeCollusion S C 0 kC) u v := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv1 := Finset.mem_filter.mp hv
      have hv2 := Finset.mem_filter.mp hv1.1
      rw [symmPad_of_gt S _ huS hv2.1 hv2.2, symmPad_of_gt S _ huS hv2.1 hv2.2]
      have hmem : v ∈ C ∨ u ∈ C := Or.inl hv1.2
      simp [mergeCollusion, splitCollusionPair, hmem]
    have hH0 :
        ∑ v ∈ (S.filter (fun v ↦ v < u)).filter (fun v ↦ v ∉ C),
            symmPad S (mergeCollusion S C 0 kC) u v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv1 := Finset.mem_filter.mp hv
      have hv2 := Finset.mem_filter.mp hv1.1
      rw [symmPad_of_gt S _ huS hv2.1 hv2.2]
      have hnot : ¬ (v ∈ C ∨ u ∈ C) := by tauto
      simp [mergeCollusion, splitCollusionPair, hnot]
    have hHeq :
        ∑ v ∈ (S.filter (fun v ↦ v < u)).filter (fun v ↦ v ∉ C),
            symmPad S (mergeCollusion S C kH kC) u v =
          ∑ v ∈ (S \ C).filter (fun v ↦ v < u), symmPad (S \ C) kH u v := by
      have hset : (S.filter (fun v ↦ v < u)).filter (fun v ↦ v ∉ C) =
          (S \ C).filter (fun v ↦ v < u) := by
        ext v; simp [Finset.mem_sdiff]; tauto
      rw [hset]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv1 := Finset.mem_filter.mp hv
      have hvS : v ∈ S := (Finset.mem_sdiff.mp hv1.1).1
      have hvNotC : v ∉ C := (Finset.mem_sdiff.mp hv1.1).2
      rw [symmPad_of_gt S _ huS hvS hv1.2, symmPad_of_gt (S \ C) _ huH hv1.1 hv1.2]
      have hnot : ¬ (v ∈ C ∨ u ∈ C) := by tauto
      simp [mergeCollusion, splitCollusionPair, hnot]
    rw [hCeq, hH0, add_zero, hHeq]
  simp only [corruptMaskShift, pairwiseMask, hgt, hlt]
  abel

end AddCommGroupHelpers

section FiniteGroupPrivacy

variable [AddCommGroup G] [Fintype G]

/-- The affine hyperplane of masked update vectors on `S` summing to `agg`. -/
noncomputable def sumHyperplane (S : Finset Id) (agg : G) : Finset (S → G) := by
  classical
  exact Finset.univ.filter fun c ↦ ∑ u : S, c u = agg

/-- Membership characterization of `sumHyperplane`. -/
theorem mem_sumHyperplane_iff (S : Finset Id) (agg : G) (c : S → G) :
    c ∈ sumHyperplane S agg ↔ ∑ u : S, c u = agg := by
  classical
  simp only [sumHyperplane, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For nonempty `S`, the affine hyperplane `sumHyperplane S agg` is nonempty. -/
theorem sumHyperplane_nonempty (S : Finset Id) (hS : S.Nonempty) (agg : G) :
    (sumHyperplane S agg).Nonempty := by
  classical
  let u₀ : S := ⟨S.min' hS, S.min'_mem hS⟩
  refine ⟨fun u ↦ if u = u₀ then agg else 0, ?_⟩
  rw [mem_sumHyperplane_iff]
  simp

/-- Ideal aggregate-only simulator (`simMaskView`): samples uniformly from the affine hyperplane
of masked profiles summing to `agg`. -/
noncomputable def simMaskView (S : Finset Id) (hS : S.Nonempty) (agg : G) : PMF (S → G) :=
  PMF.uniformOfFinset (sumHyperplane S agg) (sumHyperplane_nonempty S hS agg)

/-- Ideal masked view when each unordered client pair samples an independent uniform pad in `G`. -/
noncomputable def idealMaskedView (S : Finset Id) (x : Id → G) : PMF (S → G) :=
  (PMF.uniformOfFintype (OrderedPair S → G)).map fun k u ↦ maskUpdate S (symmPad S k) x u.1

/-- Completing a non-root assignment `(NonRoot S hS → G)` to a vector on `sumHyperplane S agg`. -/
private def completeHyperplane (S : Finset Id) (hS : S.Nonempty) (agg : G)
    (cRest : NonRoot S hS → G) : S → G :=
  fun u ↦
    if hu : u = ⟨S.min' hS, S.min'_mem hS⟩ then
      agg - ∑ v : NonRoot S hS, cRest v
    else
      cRest ⟨u, hu⟩

private lemma completeHyperplane_mem (S : Finset Id) (hS : S.Nonempty) (agg : G)
    (cRest : NonRoot S hS → G) :
    completeHyperplane S hS agg cRest ∈ sumHyperplane S agg := by
  classical
  rw [mem_sumHyperplane_iff]
  let u₀ : S := ⟨S.min' hS, S.min'_mem hS⟩
  have hsplit :
      ∑ u : S, completeHyperplane S hS agg cRest u =
        completeHyperplane S hS agg cRest u₀ +
          ∑ u ∈ Finset.univ.erase u₀, completeHyperplane S hS agg cRest u :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)).symm
  rw [hsplit]
  have hrest :
      ∑ u ∈ Finset.univ.erase u₀, completeHyperplane S hS agg cRest u =
        ∑ v : NonRoot S hS, cRest v := by
    refine Finset.sum_bij (fun u hu ↦ ⟨u, (Finset.mem_erase.mp hu).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro v _; exact ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩, rfl⟩
    · intro u hu
      have hne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
      simp [completeHyperplane, u₀, hne]
  rw [hrest]
  simp [completeHyperplane, u₀]

private def completeHyperplaneEquiv (S : Finset Id) (hS : S.Nonempty) (agg : G) :
    (NonRoot S hS → G) ≃ { c : S → G // c ∈ sumHyperplane S agg } where
  toFun cRest := ⟨completeHyperplane S hS agg cRest, completeHyperplane_mem S hS agg cRest⟩
  invFun c v := c.1 v.1
  left_inv cRest := by
    funext v
    simp [completeHyperplane, v.2]
  right_inv c := by
    classical
    ext u
    by_cases hu : u = ⟨S.min' hS, S.min'_mem hS⟩
    · subst hu
      simp only [completeHyperplane, ↓reduceDIte]
      have hsum : ∑ w : S, c.1 w = agg := (mem_sumHyperplane_iff S agg c.1).mp c.2
      let u₀ : S := ⟨S.min' hS, S.min'_mem hS⟩
      have hsplit : ∑ w : S, c.1 w = c.1 u₀ + ∑ w ∈ Finset.univ.erase u₀, c.1 w :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)).symm
      have hrest : ∑ w ∈ Finset.univ.erase u₀, c.1 w = ∑ v : NonRoot S hS, c.1 v.1 := by
        refine Finset.sum_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp hw).1⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro a _ b _ h; exact congrArg Subtype.val h
        · intro v _; exact ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩, rfl⟩
        · intro _ _; rfl
      rw [← hrest]
      have hagg : c.1 u₀ + ∑ w ∈ Finset.univ.erase u₀, c.1 w = agg := by
        rw [← hsplit, hsum]
      calc
        agg - ∑ w ∈ Finset.univ.erase u₀, c.1 w
            = (c.1 u₀ + ∑ w ∈ Finset.univ.erase u₀, c.1 w) -
                ∑ w ∈ Finset.univ.erase u₀, c.1 w := by rw [hagg]
        _ = c.1 u₀ := by abel
    · simp [completeHyperplane, hu]

private lemma map_completeHyperplane_uniform (S : Finset Id) (hS : S.Nonempty) (agg : G) :
    (PMF.uniformOfFintype (NonRoot S hS → G)).map (completeHyperplane S hS agg) =
      simMaskView S hS agg := by
  classical
  have hcard : Fintype.card (NonRoot S hS → G) = (sumHyperplane S agg).card := by
    rw [Fintype.card_congr (completeHyperplaneEquiv S hS agg), Fintype.card_coe]
  ext c
  rw [PMF.map_apply, simMaskView, PMF.uniformOfFinset_apply]
  by_cases hc : c ∈ sumHyperplane S agg
  · simp only [hc, ↓reduceIte]
    let cRest : NonRoot S hS → G := (completeHyperplaneEquiv S hS agg).symm ⟨c, hc⟩
    rw [tsum_eq_single cRest]
    · have hEq : completeHyperplane S hS agg cRest = c :=
        congrArg Subtype.val ((completeHyperplaneEquiv S hS agg).apply_symm_apply ⟨c, hc⟩)
      simp only [hEq, ↓reduceIte, PMF.uniformOfFintype_apply, hcard]
    · intro b hb
      have hne : c ≠ completeHyperplane S hS agg b := fun hEq ↦ hb <| by
        have hsub : completeHyperplaneEquiv S hS agg b = ⟨c, hc⟩ := Subtype.ext hEq.symm
        exact (completeHyperplaneEquiv S hS agg).injective (by simpa [cRest] using hsub)
      simp [hne]
  · simp only [hc, ↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun b ↦ ?_
    have hne : c ≠ completeHyperplane S hS agg b := fun hEq ↦
      hc (hEq ▸ completeHyperplane_mem S hS agg b)
    simp [hne]

/-- **Exact Information-Theoretic Privacy of Masking-Based Secure Aggregation**:
For any nonempty active client set `S` and any local update profile `x : Id → G`,
the distribution of masked updates under independent uniform pairwise pads is identically
equal to the uniform distribution on the affine hyperplane of vectors summing to `∑ u ∈ S, x u`
(`main.tex:141-149,302,346-347`). -/
theorem idealMaskedView_eq_simMaskView (S : Finset Id) (hS : S.Nonempty) (x : Id → G) :
    idealMaskedView S x = simMaskView S hS (∑ u ∈ S, x u) := by
  let agg := ∑ u ∈ S, x u
  have hprod :
      PMF.uniformOfFintype (OrderedPair S → G) =
        (PMF.uniformOfFintype (NonStarPair S hS → G)).bind fun kNonStar ↦
          (PMF.uniformOfFintype (NonRoot S hS → G)).map fun kStar ↦
            mergeStarNonStar S hS kStar kNonStar := by
    have h1 := PMF.uniformOfFintype_prod (NonStarPair S hS → G) (NonRoot S hS → G)
    let eSwap : ((NonStarPair S hS → G) × (NonRoot S hS → G)) ≃ (OrderedPair S → G) :=
      (Equiv.prodComm _ _).trans (equivPiStarNonStar S hS).symm
    have h2 : (PMF.uniformOfFintype ((NonStarPair S hS → G) × (NonRoot S hS → G))).map
        (fun p ↦ mergeStarNonStar S hS p.2 p.1) = PMF.uniformOfFintype (OrderedPair S → G) := by
      have heq : (fun p : (NonStarPair S hS → G) × (NonRoot S hS → G) ↦
          mergeStarNonStar S hS p.2 p.1) = ⇑eSwap := by
        funext ⟨g, f⟩; rfl
      rw [heq]
      exact PMF.uniformOfFintype_map_equiv eSwap
    rw [← h2, ← h1, PMF.map_bind]
    congr 1; funext kNonStar
    rw [PMF.map_comp]; rfl
  rw [idealMaskedView, hprod, PMF.map_bind]
  have hinner (kNonStar : NonStarPair S hS → G) :
      ((PMF.uniformOfFintype (NonRoot S hS → G)).map fun kStar ↦
        mergeStarNonStar S hS kStar kNonStar).map
          (fun k (u : S) ↦ maskUpdate S (symmPad S k) x u.1) =
        simMaskView S hS agg := by
    rw [PMF.map_comp]
    let base : NonRoot S hS → G :=
      fun v ↦ maskUpdate S (symmPad S (mergeStarNonStar S hS 0 kNonStar)) x v.1.1
    let shiftEquiv : (NonRoot S hS → G) ≃ (NonRoot S hS → G) :=
      { toFun := fun kStar v ↦ base v - kStar v
        invFun := fun y v ↦ base v - y v
        left_inv := fun kStar ↦ by funext v; exact sub_sub_cancel _ _
        right_inv := fun y ↦ by funext v; exact sub_sub_cancel _ _ }
    have hcomp :
        ((fun k (u : S) ↦ maskUpdate S (symmPad S k) x u.1) ∘
          (fun kStar ↦ mergeStarNonStar S hS kStar kNonStar)) =
        (completeHyperplane S hS agg) ∘ shiftEquiv := by
      funext kStar
      simp only [Function.comp_apply]
      have hmem : (fun u : S ↦
          maskUpdate S (symmPad S (mergeStarNonStar S hS kStar kNonStar)) x u.1) ∈
          sumHyperplane S agg := by
        rw [mem_sumHyperplane_iff]
        exact sum_subtype_maskUpdate_symmPad S _ x
      have hrec := congrArg Subtype.val
        ((completeHyperplaneEquiv S hS agg).apply_symm_apply ⟨_, hmem⟩)
      dsimp only [completeHyperplaneEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hrec
      rw [← hrec]
      congr 1
      funext v
      exact maskUpdate_merge_nonRoot S hS kStar kNonStar x v
    rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv shiftEquiv]
    exact map_completeHyperplane_uniform S hS agg
  simp_rw [hinner]
  exact PMF.bind_const _ _

/-- **Input Indistinguishability**: Any two client update profiles with the same aggregate sum
produce identically distributed ideal masked views. -/
theorem idealMaskedView_eq_of_sum_eq (S : Finset Id) (x y : Id → G)
    (hsum : ∑ u ∈ S, x u = ∑ u ∈ S, y u) :
    idealMaskedView S x = idealMaskedView S y := by
  by_cases hS : S.Nonempty
  · rw [idealMaskedView_eq_simMaskView S hS x, idealMaskedView_eq_simMaskView S hS y, hsum]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp only [idealMaskedView]
    congr 1; funext k u; exact absurd u.2 (Finset.notMem_empty u.1)

/-- **Zero Posterior Information Leakage**: For any prior over profiles with fixed sum `agg`,
conditioning on any observed masked view leaves the posterior equal to the prior. -/
theorem idealMaskedView_posterior_eq_prior (S : Finset Id) (agg : G)
    (prior : PMF { x : Id → G // ∑ u ∈ S, x u = agg })
    (c : S → G) (hc : c ∈ (prior.bind fun x ↦ idealMaskedView S x.1).support) :
    PMF.posteriorDist prior (fun x ↦ idealMaskedView S x.1) c hc = prior :=
  PMF.posteriorDist_eq_prior_of_outputIndist prior (fun x ↦ idealMaskedView S x.1)
    (fun x₀ x₁ ↦ idealMaskedView_eq_of_sum_eq S x₀.1 x₁.1 (x₀.2.trans x₁.2.symm)) c hc

/-- Joint view of a semi-honest aggregator colluding with a client coalition `C ⊆ S`:
consists of all masked updates together with every pairwise pad incident to `C`. -/
noncomputable def collusionView (S C : Finset Id) (x : Id → G) :
    PMF ((S → G) × (CorruptPair S C → G)) :=
  (PMF.uniformOfFintype (OrderedPair S → G)).map fun k ↦
    (fun u ↦ maskUpdate S (symmPad S k) x u.1, fun p ↦ k p.1)

/-- **Collusion Resilience (`main.tex:359`)**: Against any corrupted client coalition `C ⊆ S`
colluding with a semi-honest aggregator, the joint view of all masked updates and all pads
incident to `C` depends solely on the corrupted clients' inputs and the honest aggregate
`∑ u ∈ S \ C, x u`. -/
theorem idealMaskedView_collusion_indist (S C : Finset Id) (x y : Id → G)
    (hC : ∀ u ∈ S, u ∈ C → x u = y u)
    (hH : ∑ u ∈ S \ C, x u = ∑ u ∈ S \ C, y u) :
    collusionView S C x = collusionView S C y := by
  classical
  have hprod :
      PMF.uniformOfFintype (OrderedPair S → G) =
        (PMF.uniformOfFintype (CorruptPair S C → G)).bind fun kC ↦
          (PMF.uniformOfFintype (OrderedPair (S \ C) → G)).map fun kH ↦
            mergeCollusion S C kH kC := by
    have h1 := PMF.uniformOfFintype_prod (CorruptPair S C → G) (OrderedPair (S \ C) → G)
    let eSwap : ((CorruptPair S C → G) × (OrderedPair (S \ C) → G)) ≃ (OrderedPair S → G) :=
      (Equiv.prodComm _ _).trans (equivPiCollusion S C).symm
    have h2 : (PMF.uniformOfFintype ((CorruptPair S C → G) × (OrderedPair (S \ C) → G))).map
        (fun p ↦ mergeCollusion S C p.2 p.1) = PMF.uniformOfFintype (OrderedPair S → G) := by
      have heq : (fun p : (CorruptPair S C → G) × (OrderedPair (S \ C) → G) ↦
          mergeCollusion S C p.2 p.1) = ⇑eSwap := by
        funext ⟨g, f⟩; rfl
      rw [heq]
      exact PMF.uniformOfFintype_map_equiv eSwap
    rw [← h2, ← h1, PMF.map_bind]
    congr 1; funext kC
    rw [PMF.map_comp]; rfl
  simp only [collusionView, hprod, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun kC ↦ ?_)
  let combine (z : Id → G) (mH : (↑(S \ C) : Type _) → G) : (S → G) × (CorruptPair S C → G) :=
    (fun u ↦ if hu : u.1 ∈ C then z u.1 + corruptMaskShift S C kC u.1
      else mH ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩, kC)
  have hcombine_eq : combine x = combine y := by
    funext mH
    refine Prod.ext (funext fun u ↦ ?_) rfl
    by_cases hu : u.1 ∈ C
    · simp [combine, hu, hC u.1 u.2 hu]
    · simp [combine, hu]
  have hfactor (z : Id → G) :
      ((PMF.uniformOfFintype (OrderedPair (S \ C) → G)).map fun kH ↦
        mergeCollusion S C kH kC).map
          (fun k ↦ (fun u : S ↦ maskUpdate S (symmPad S k) z u.1, fun p ↦ k p.1)) =
        (idealMaskedView (S \ C) (fun u ↦ z u + corruptMaskShift S C kC u)).map (combine z) := by
    rw [PMF.map_comp, idealMaskedView, PMF.map_comp]
    congr 1
    funext kH
    refine Prod.ext (funext fun u ↦ ?_)
      (funext fun p ↦ by simp [combine, mergeCollusion, splitCollusionPair, p.2])
    by_cases hu : u.1 ∈ C
    · simp only [Function.comp_apply, combine, hu, ↓reduceDIte, maskUpdate,
        pairwiseMask_mergeCollusion_corrupt S C kH kC u.2 hu]
    · simp only [Function.comp_apply, combine, hu, ↓reduceDIte, maskUpdate,
        pairwiseMask_mergeCollusion_honest S C kH kC u.2 hu]
      exact (add_assoc _ _ _).symm
  rw [hfactor x, hfactor y, hcombine_eq]
  congr 1
  refine idealMaskedView_eq_of_sum_eq (S \ C) _ _ ?_
  simp only [Finset.sum_add_distrib, hH]

end FiniteGroupPrivacy

end InformationTheoreticPrivacy

section PRGPrivacy

variable {Id Seed G : Type*} [LinearOrder Id] [AddCommGroup G] [Fintype G]
  [Fintype Seed] [Nonempty Seed]

/-- Masked update distribution when each unordered client pair derives its pad from an
independent uniform seed via a PRG `G : Cslib.Crypto.PRG.Generator Seed G` (`main.tex:148`). -/
noncomputable def prgMaskedView (prg : Generator Seed G) (S : Finset Id) (x : Id → G) :
    PMF (S → G) :=
  (PMF.uniformOfFintype (OrderedPair S → Seed)).map fun seeds u ↦
    maskUpdate S (symmPad S (fun p ↦ prg (seeds p))) x u.1

/-- The `k`-th hybrid pad distribution on `OrderedPair S`: pairs at indices `< k` (under `e`)
use truly uniform pads in `G`, while pairs at indices `≥ k` use `prg.outputDist`. -/
noncomputable def hybridPadDist (prg : Generator Seed G) (S : Finset Id)
    (e : Fin (Fintype.card (OrderedPair S)) ≃ OrderedPair S) (k : ℕ) :
    PMF (OrderedPair S → G) :=
  PMF.pi fun p ↦ if (e.symm p).val < k then PMF.uniformOfFintype G else prg.outputDist

/-- The `k`-th hybrid masked view distribution. -/
noncomputable def hybridMaskedView (prg : Generator Seed G) (S : Finset Id)
    (x : Id → G) (e : Fin (Fintype.card (OrderedPair S)) ≃ OrderedPair S) (k : ℕ) :
    PMF (S → G) :=
  (hybridPadDist prg S e k).map fun pads u ↦ maskUpdate S (symmPad S pads) x u.1

/-- Single-pair PRG distinguisher reduction at hybrid index `k`: inserts the challenge `g : G`
at pair `e ⟨k, hk⟩`, samples all other pairs from `hybridPadDist`, masks `x`, and invokes `A`. -/
noncomputable def pairHybridReduction (prg : Generator Seed G) (S : Finset Id)
    (x : Id → G) (A : (S → G) → PMF Bool)
    (e : Fin (Fintype.card (OrderedPair S)) ≃ OrderedPair S)
    (k : ℕ) (hk : k < Fintype.card (OrderedPair S)) : Adversary G :=
  fun g ↦
    (PMF.pi (Function.update
      (fun p ↦ if (e.symm p).val < k then PMF.uniformOfFintype G else prg.outputDist)
      (e ⟨k, hk⟩) (PMF.pure g))).bind fun pads ↦
      A (fun u ↦ maskUpdate S (symmPad S pads) x u.1)

private lemma hybridMaskedView_zero (prg : Generator Seed G) (S : Finset Id)
    (x : Id → G) (e : Fin (Fintype.card (OrderedPair S)) ≃ OrderedPair S) :
    hybridMaskedView prg S x e 0 = prgMaskedView prg S x := by
  have hpi : hybridPadDist prg S e 0 =
      (PMF.uniformOfFintype (OrderedPair S → Seed)).map fun seeds p ↦ prg (seeds p) := by
    simp only [hybridPadDist, Nat.not_lt_zero, ↓reduceIte]
    change PMF.pi (fun _ : OrderedPair S ↦ (PMF.uniformOfFintype Seed).map prg) = _
    rw [PMF.pi_map, PMF.pi_uniformOfFintype]
  rw [hybridMaskedView, hpi, PMF.map_comp]
  rfl

private lemma hybridMaskedView_card (prg : Generator Seed G) (S : Finset Id)
    (x : Id → G) (e : Fin (Fintype.card (OrderedPair S)) ≃ OrderedPair S) :
    hybridMaskedView prg S x e (Fintype.card (OrderedPair S)) = idealMaskedView S x := by
  have hpi : hybridPadDist prg S e (Fintype.card (OrderedPair S)) =
      PMF.uniformOfFintype (OrderedPair S → G) := by
    simp only [hybridPadDist, Fin.is_lt, ↓reduceIte, PMF.pi_uniformOfFintype]
  rw [hybridMaskedView, hpi, idealMaskedView]

private lemma hybrid_step_real (prg : Generator Seed G) (S : Finset Id)
    (x : Id → G) (A : (S → G) → PMF Bool)
    (e : Fin (Fintype.card (OrderedPair S)) ≃ OrderedPair S)
    (k : ℕ) (hk : k < Fintype.card (OrderedPair S)) :
    prg.realExperiment (pairHybridReduction prg S x A e k hk) =
      (hybridMaskedView prg S x e k).bind A := by
  let dists : OrderedPair S → PMF G :=
    fun p ↦ if (e.symm p).val < k then PMF.uniformOfFintype G else prg.outputDist
  have hAt : dists (e ⟨k, hk⟩) = prg.outputDist := by
    simp [dists]
  change prg.outputDist.bind (fun g ↦
    (PMF.pi (Function.update dists (e ⟨k, hk⟩) (PMF.pure g))).bind fun pads ↦
      A (fun u ↦ maskUpdate S (symmPad S pads) x u.1)) = _
  rw [← hAt, ← PMF.bind_bind, PMF.pi_bind_update dists (e ⟨k, hk⟩)]
  rw [hybridMaskedView, hybridPadDist, PMF.bind_map]
  rfl

private lemma hybrid_step_ideal (prg : Generator Seed G) (S : Finset Id)
    (x : Id → G) (A : (S → G) → PMF Bool)
    (e : Fin (Fintype.card (OrderedPair S)) ≃ OrderedPair S)
    (k : ℕ) (hk : k < Fintype.card (OrderedPair S)) :
    Generator.idealExperiment (pairHybridReduction prg S x A e k hk) =
      (hybridMaskedView prg S x e (k + 1)).bind A := by
  let dists1 : OrderedPair S → PMF G :=
    fun p ↦ if (e.symm p).val < k + 1 then PMF.uniformOfFintype G else prg.outputDist
  let dists0 : OrderedPair S → PMF G :=
    fun p ↦ if (e.symm p).val < k then PMF.uniformOfFintype G else prg.outputDist
  have hupd (g : G) :
      Function.update dists0 (e ⟨k, hk⟩) (PMF.pure g) =
        Function.update dists1 (e ⟨k, hk⟩) (PMF.pure g) := by
    funext p
    by_cases hp : p = e ⟨k, hk⟩
    · simp [hp]
    · simp only [Function.update_of_ne hp, dists0, dists1]
      have hne : (e.symm p).val ≠ k := by
        intro hval
        apply hp
        have hfin : e.symm p = ⟨k, hk⟩ := Fin.ext hval
        simpa using congrArg e hfin
      have hiff : (e.symm p).val < k ↔ (e.symm p).val < k + 1 := by omega
      simp [hiff]
  have hAt : dists1 (e ⟨k, hk⟩) = PMF.uniformOfFintype G := by
    simp [dists1]
  change (PMF.uniformOfFintype G).bind (fun g ↦
    (PMF.pi (Function.update dists0 (e ⟨k, hk⟩) (PMF.pure g))).bind fun pads ↦
      A (fun u ↦ maskUpdate S (symmPad S pads) x u.1)) = _
  simp_rw [hupd]
  rw [← hAt, ← PMF.bind_bind, PMF.pi_bind_update dists1 (e ⟨k, hk⟩)]
  rw [hybridMaskedView, hybridPadDist, PMF.bind_map]
  rfl

/-- **Computational PRG-Based Masking Privacy (`main.tex:148,346-347`)**:
If each pairwise pad is derived from an independent uniform seed using a `(Admissible, ε)`-secure
PRG `prg`, then any distinguisher `A` whose pairwise hybrid reductions are admissible distinguishes
`prgMaskedView prg S x` from the aggregate-only simulator `simMaskView S hS (∑ u ∈ S, x u)`
with advantage at most `(S.card.choose 2) * ε`. -/
theorem prgMaskedView_advantage_le_sim (prg : Generator Seed G) (S : Finset Id)
    (hS : S.Nonempty) (x : Id → G) (A : (S → G) → PMF Bool)
    (Admissible : Adversary G → Prop) (ε : ℝ≥0)
    (hprg : prg.Secure Admissible ε)
    (e : Fin (Fintype.card (OrderedPair S)) ≃ OrderedPair S)
    (hadm : ∀ k (hk : k < Fintype.card (OrderedPair S)),
      Admissible (pairHybridReduction prg S x A e k hk)) :
    Game.advantage ((prgMaskedView prg S x).bind A)
        ((simMaskView S hS (∑ u ∈ S, x u)).bind A) ≤
      (S.card.choose 2 : ℝ≥0) * ε := by
  let N := Fintype.card (OrderedPair S)
  let games : ℕ → Game := fun k ↦ (hybridMaskedView prg S x e k).bind A
  have h0 : games 0 = (prgMaskedView prg S x).bind A := by
    simp [games, hybridMaskedView_zero]
  have hN : games N = (simMaskView S hS (∑ u ∈ S, x u)).bind A := by
    simp [games, N, hybridMaskedView_card, idealMaskedView_eq_simMaskView S hS x]
  rw [← h0, ← hN, ← card_orderedPair S]
  refine Game.advantage_hybrid_le games N ε fun k hk ↦ ?_
  have hstep : (Game.advantage (games k) (games (k + 1)) : ℝ) =
      prg.advantage (pairHybridReduction prg S x A e k hk) := by
    rw [Generator.advantage_eq_game, hybrid_step_real, hybrid_step_ideal]
  exact NNReal.coe_le_coe.mp (hstep ▸ hprg _ (hadm k hk))

/-- **Computational Input Indistinguishability**: For any two equal-sum update profiles `x, y`,
distinguishing their PRG-masked views has advantage at most `2 * (S.card.choose 2) * ε`. -/
theorem prgMaskedView_indist_of_sum_eq (prg : Generator Seed G) (S : Finset Id)
    (hS : S.Nonempty) (x y : Id → G) (hsum : ∑ u ∈ S, x u = ∑ u ∈ S, y u)
    (A : (S → G) → PMF Bool) (Admissible : Adversary G → Prop) (ε : ℝ≥0)
    (hprg : prg.Secure Admissible ε)
    (e : Fin (Fintype.card (OrderedPair S)) ≃ OrderedPair S)
    (hadmX : ∀ k (hk : k < Fintype.card (OrderedPair S)),
      Admissible (pairHybridReduction prg S x A e k hk))
    (hadmY : ∀ k (hk : k < Fintype.card (OrderedPair S)),
      Admissible (pairHybridReduction prg S y A e k hk)) :
    Game.advantage ((prgMaskedView prg S x).bind A) ((prgMaskedView prg S y).bind A) ≤
      2 * (S.card.choose 2 : ℝ≥0) * ε := by
  have hx := prgMaskedView_advantage_le_sim prg S hS x A Admissible ε hprg e hadmX
  have hy := prgMaskedView_advantage_le_sim prg S hS y A Admissible ε hprg e hadmY
  rw [← hsum] at hy
  calc
    Game.advantage ((prgMaskedView prg S x).bind A) ((prgMaskedView prg S y).bind A)
        ≤ Game.advantage ((prgMaskedView prg S x).bind A)
            ((simMaskView S hS (∑ u ∈ S, x u)).bind A) +
          Game.advantage ((simMaskView S hS (∑ u ∈ S, x u)).bind A)
            ((prgMaskedView prg S y).bind A) := Game.advantage_triangle _ _ _
    _ = Game.advantage ((prgMaskedView prg S x).bind A)
            ((simMaskView S hS (∑ u ∈ S, x u)).bind A) +
          Game.advantage ((prgMaskedView prg S y).bind A)
            ((simMaskView S hS (∑ u ∈ S, x u)).bind A) := by
          rw [Game.advantage_comm ((simMaskView S hS (∑ u ∈ S, x u)).bind A)]
    _ ≤ (S.card.choose 2 : ℝ≥0) * ε + (S.card.choose 2 : ℝ≥0) * ε := add_le_add hx hy
    _ = 2 * (S.card.choose 2 : ℝ≥0) * ε := by ring

end PRGPrivacy

end Papers.arxiv_2509_05162
