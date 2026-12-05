module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh,
   "Cryptographic Strengthening of MST3 cryptosystem via Automorphism Group of Suzuki Function
   Fields", arXiv:2504.07318, https://arxiv.org/abs/2504.07318. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic Signatures, Random Covers, and the Generic MST3 Cryptosystem

This module formalizes Definition 1 (logarithmic signatures, random covers, and the canonical
mixed-radix bijection $\tau$) and the generic MST3 key generation, encryption, and decryption
algorithm (Steps 1–12) from `arXiv:2504.07318` ("MST Cryptosystems" and "The Main Steps of the
Encryption Algorithm", `paper.md:61-108`).

## Main definitions

* `mixedRadixPlace`: the mixed-radix place values $m_i = \prod_{j < i} r_j$ (`paper.md:65`).
* `mixedRadixEquiv`: the canonical mixed-radix bijection
  $\tau : (\prod_{i : \mathrm{Fin}\, s} \mathrm{Fin}(r_i)) \simeq \mathrm{Fin}(\prod_i r_i)$
  satisfying $\tau(j) = \sum_{i} j_i m_i$ (`paper.md:65`).
* `BlockArray G r`: a block sequence $\alpha = [A_1, \dots, A_s]$ of type $(r_1, \dots, r_s)$
  with ordered product evaluation `BlockArray.eval` (`paper.md:67`).
* `BlockArray.IsCoverOf`, `BlockArray.IsLogSignatureOn`: random covers and logarithmic signatures
  (`paper.md:65-69, 79-81`).
* `MST3System G r`: a generic MST3 key-generation instance $(\beta, \alpha, t, f)$ over a group
  $G$ with center $Z(G)$ (Steps 1–5, `paper.md:79-87`).
* `MST3System.gamma`, `MST3System.encrypt`, `MST3System.step9`, `MST3System.decrypt`: the
  public array $\gamma$, encryption map $(y_1, y_2)$, Step 9 recovery expression
  $y_2 t_s^{-1} f(y_1)^{-1} t_0$, and full decryption (Steps 5–12, `paper.md:86-106`).

## Main results

* `mixedRadixEquiv_val`: proves $(\tau(j)).\mathrm{val} = \sum_i j_i \cdot m_i$.
* `MST3System.eval_gamma_eq`, `MST3System.eval_gamma_eq_beta_mul`: proves the telescoping product
  identity $\gamma'(R) = t_0^{-1} f(\alpha'(R)) \beta'(R) t_s = \beta'(R) t_0^{-1} f(\alpha'(R))
  t_s$
  (Steps 7 and 10, `paper.md:91, 100-101`).
* `MST3System.step9_encrypt_eq`: exact identity
  $y_2 t_s^{-1} f(y_1)^{-1} t_0 = \beta'(R) f(x)^{-1}$.
* `refute_mst3_step9_without_ker_cond`: concrete nonabelian counterexample showing that Step 9–10
  (`paper.md:96-103`) fails without the condition $f(x) = 1$ (e.g., $Z(G) \le \ker f$).
* `MST3System.decrypt_encrypt`: sharp repaired correctness theorem proving that under $f(x) = 1$
  (in particular $Z(G) \le \ker f$ and $x \in Z(G)$), Steps 9–12 uniquely recover $R$ and $x$.
* `mst3_dihedral4_witness`: unconditional intended-domain non-vacuity witness on the nonabelian
  dihedral group $D_4$ with nontrivial center $Z(D_4)$ and $Z(D_4) \le \ker f$.
-/

public section

namespace Papers.arxiv_2504_07318

section MixedRadix

/-- The $i$-th mixed-radix place value $m_i = \prod_{j < i} r_j$ (`paper.md:65`). -/
public def mixedRadixPlace {s : ℕ} (r : Fin s → ℕ) (i : Fin s) : ℕ :=
  ∏ j ∈ Finset.univ.filter (· < i), r j

/-- The first place value is $m_0 = 1$ (`paper.md:65`). -/
@[simp]
public theorem mixedRadixPlace_zero {s : ℕ} (r : Fin (s + 1) → ℕ) :
    mixedRadixPlace r 0 = 1 := by
  simp only [mixedRadixPlace]
  have hempty : Finset.univ.filter (· < (0 : Fin (s + 1))) = ∅ := by
    ext j
    simp
  rw [hempty, Finset.prod_empty]

/-- Recurrence $m_{i+1} = r_0 \cdot m'_i$ for mixed-radix place values. -/
public theorem mixedRadixPlace_succ {s : ℕ} (r : Fin (s + 1) → ℕ) (i : Fin s) :
    mixedRadixPlace r i.succ = r 0 * mixedRadixPlace (fun j : Fin s ↦ r j.succ) i := by
  simp only [mixedRadixPlace]
  have hset :
      Finset.univ.filter (· < i.succ) =
        insert (0 : Fin (s + 1))
          ((Finset.univ.filter (· < i)).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp [Fin.succ_pos]
    · simp only [Fin.succ_lt_succ_iff, Fin.succ_ne_zero, false_or]
      constructor
      · intro hj
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j', hj', heq⟩
        exact Fin.succ_injective _ heq ▸ hj'
  rw [hset, Finset.prod_insert]
  · rw [Finset.prod_map]
    rfl
  · simp

private lemma prod_pos_of_pos {s : ℕ} {r : Fin s → ℕ} (hr : ∀ i, 0 < r i) :
    0 < ∏ i : Fin s, r i :=
  Finset.prod_pos fun i _ ↦ hr i

/-- Auxiliary recursive mixed-radix bijection
$(\prod_i \mathrm{Fin}(r_i)) \simeq \mathrm{Fin}(\prod_i r_i)$. -/
private def mixedRadixEquivAux :
    ∀ {s : ℕ} (r : Fin s → ℕ) (_hr : ∀ i, 0 < r i),
      (∀ i : Fin s, Fin (r i)) ≃ Fin (∏ i : Fin s, r i)
  | 0, _, _ =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ i ↦ i.elim0
      left_inv := fun j ↦ funext fun i ↦ i.elim0
      right_inv := fun x ↦ by
        apply Fin.ext
        have hx : x.val < 1 := by
          have h := x.isLt
          simp only [Finset.univ_eq_empty, Finset.prod_empty] at h
          exact h
        change 0 = x.val
        omega }
  | s + 1, r, hr =>
    let r' : Fin s → ℕ := fun i ↦ r i.succ
    let hr' : ∀ i, 0 < r' i := fun i ↦ hr i.succ
    let eTail := mixedRadixEquivAux r' hr'
    let M : ℕ := ∏ i : Fin s, r' i
    have hprod : ∏ i : Fin (s + 1), r i = r 0 * M := Fin.prod_univ_succ r
    have hlt_bound : ∀ (a : Fin (r 0)) (b : Fin M), a.val + r 0 * b.val < r 0 * M := by
      intro a b
      calc
        a.val + r 0 * b.val < r 0 + r 0 * b.val := Nat.add_lt_add_right a.isLt _
        _ = r 0 * (b.val + 1) := by ring
        _ ≤ r 0 * M := Nat.mul_le_mul_left (r 0) b.isLt
    { toFun := fun j ↦
        ⟨(j 0).val + r 0 * (eTail (fun i ↦ j i.succ)).val, by
          rw [hprod]
          exact hlt_bound (j 0) (eTail (fun i ↦ j i.succ))⟩
      invFun := fun x ↦
        have hx : x.val < r 0 * M := hprod ▸ x.isLt
        have hdiv : x.val / r 0 < M := Nat.div_lt_of_lt_mul hx
        Fin.cons ⟨x.val % r 0, Nat.mod_lt x.val (hr 0)⟩
          (eTail.symm ⟨x.val / r 0, hdiv⟩)
      left_inv := fun j ↦ by
        ext i
        refine Fin.cases ?_ (fun k ↦ ?_) i
        · simp only [Fin.cons_zero]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (j 0).isLt]
        · simp only [Fin.cons_succ]
          have hdiv_eq :
              ((j 0).val + r 0 * (eTail (fun i ↦ j i.succ)).val) / r 0 =
                (eTail (fun i ↦ j i.succ)).val := by
            rw [Nat.add_mul_div_left _ _ (hr 0), Nat.div_eq_of_lt (j 0).isLt, zero_add]
          have hfin :
              (⟨((j 0).val + r 0 * (eTail (fun i ↦ j i.succ)).val) / r 0,
                  Nat.div_lt_of_lt_mul (hlt_bound (j 0) (eTail (fun i ↦ j i.succ)))⟩ : Fin M) =
                eTail (fun i ↦ j i.succ) :=
            Fin.ext hdiv_eq
          rw [hfin, eTail.symm_apply_apply]
      right_inv := fun x ↦ by
        ext
        dsimp only
        rw [Fin.cons_zero]
        have hx : x.val < r 0 * M := hprod ▸ x.isLt
        have hdiv : x.val / r 0 < M := Nat.div_lt_of_lt_mul hx
        have htail :
            (fun i : Fin s ↦
              (Fin.cons (α := fun i : Fin (s + 1) ↦ Fin (r i))
                ⟨x.val % r 0, Nat.mod_lt x.val (hr 0)⟩
                (eTail.symm ⟨x.val / r 0, hdiv⟩)) i.succ) =
              eTail.symm ⟨x.val / r 0, hdiv⟩ := by
          funext i
          exact Fin.cons_succ _ _ i
        rw [htail, eTail.apply_symm_apply]
        exact Nat.mod_add_div x.val (r 0) }

/-- The canonical mixed-radix bijection
$\tau : (\prod_{i : \mathrm{Fin}\, s} \mathrm{Fin}(r_i)) \simeq \mathrm{Fin}(\prod_i r_i)$
of Definition 1 (`paper.md:65`). -/
public def mixedRadixEquiv {s : ℕ} {r : Fin s → ℕ} (hr : ∀ i, 0 < r i) :
    (∀ i : Fin s, Fin (r i)) ≃ Fin (∏ i : Fin s, r i) :=
  mixedRadixEquivAux r hr

/-- Definition 1 formula (`paper.md:65`):
$(\tau(j_1, \dots, j_s)).\mathrm{val} = \sum_{i=1}^s j_i \cdot m_i$. -/
public theorem mixedRadixEquiv_val {s : ℕ} {r : Fin s → ℕ} (hr : ∀ i, 0 < r i)
    (j : ∀ i : Fin s, Fin (r i)) :
    (mixedRadixEquiv hr j).val = ∑ i : Fin s, (j i).val * mixedRadixPlace r i := by
  induction s with
  | zero =>
    simp [mixedRadixEquiv, mixedRadixEquivAux]
  | succ s ih =>
    change (j 0).val + r 0 * (mixedRadixEquiv (fun i : Fin s ↦ hr i.succ)
      (fun i : Fin s ↦ j i.succ)).val = _
    rw [ih (fun i ↦ hr i.succ) (fun i ↦ j i.succ), Fin.sum_univ_succ, mixedRadixPlace_zero,
      mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mixedRadixPlace_succ]
    ring

end MixedRadix

section BlockArrays

/-- A block array $\alpha = [A_1, \dots, A_s]$ of type $(r_1, \dots, r_s)$ with entries in a
group $G$ (Definition 1, `paper.md:65-69`). -/
@[ext]
public structure BlockArray (G : Type*) {s : ℕ} (r : Fin s → ℕ) where
  /-- The $(i, j)$-th entry $a_{i, j} \in G$ of block $A_i$. -/
  entry : ∀ i : Fin s, Fin (r i) → G

/-- Ordered group product $\prod_{i=1}^s a_{i, j_i}$ of a tuple of block indices in a
(possibly nonabelian) monoid $G$ (`paper.md:67`). -/
public def BlockArray.evalTuple {G : Type*} [Monoid G] {s : ℕ} {r : Fin s → ℕ}
    (α : BlockArray G r) (j : ∀ i : Fin s, Fin (r i)) : G :=
  ((List.finRange s).map fun i ↦ α.entry i (j i)).prod

/-- The induced mapping $\alpha' : \mathrm{Fin}(m) \to G$ of Definition 1 (`paper.md:67`),
defined by $\alpha'(x) = a_{1, j_1} \cdot a_{2, j_2} \cdots a_{s, j_s}$ where
$(j_1, \dots, j_s) = \tau^{-1}(x)$. -/
public def BlockArray.eval {G : Type*} [Monoid G] {s : ℕ} {r : Fin s → ℕ}
    (hr : ∀ i, 0 < r i) (α : BlockArray G r) (x : Fin (∏ i : Fin s, r i)) : G :=
  α.evalTuple ((mixedRadixEquiv hr).symm x)

/-- Evaluating $\alpha'$ at $\tau(j)$ equals the ordered block product at $j$. -/
@[simp]
public theorem BlockArray.eval_mixedRadixEquiv {G : Type*} [Monoid G] {s : ℕ} {r : Fin s → ℕ}
    (hr : ∀ i, 0 < r i) (α : BlockArray G r) (j : ∀ i : Fin s, Fin (r i)) :
    α.eval hr (mixedRadixEquiv hr j) = α.evalTuple j := by
  simp only [BlockArray.eval, Equiv.symm_apply_apply]

/-- Applying a monoid homomorphism commutes with `BlockArray.evalTuple`. -/
public theorem BlockArray.map_evalTuple {G H : Type*} [Monoid G] [Monoid H]
    {s : ℕ} {r : Fin s → ℕ} (φ : G →* H) (α : BlockArray G r) (j : ∀ i : Fin s, Fin (r i)) :
    φ (α.evalTuple j) =
      (BlockArray.mk fun i k ↦ φ (α.entry i k)).evalTuple j := by
  simp only [BlockArray.evalTuple, map_list_prod, List.map_map]
  rfl

/-- Applying a monoid homomorphism commutes with `BlockArray.eval`. -/
public theorem BlockArray.map_eval {G H : Type*} [Monoid G] [Monoid H]
    {s : ℕ} {r : Fin s → ℕ} (hr : ∀ i, 0 < r i) (φ : G →* H) (α : BlockArray G r)
    (x : Fin (∏ i : Fin s, r i)) :
    φ (α.eval hr x) = (BlockArray.mk fun i k ↦ φ (α.entry i k)).eval hr x :=
  α.map_evalTuple φ ((mixedRadixEquiv hr).symm x)

/-- Every entry lying in a subgroup $H$ implies the ordered product lies in $H$. -/
public theorem BlockArray.evalTuple_mem {G : Type*} [Group G] {s : ℕ} {r : Fin s → ℕ}
    {H : Subgroup G} {α : BlockArray G r} (hα : ∀ i k, α.entry i k ∈ H)
    (j : ∀ i : Fin s, Fin (r i)) :
    α.evalTuple j ∈ H := by
  simp only [BlockArray.evalTuple]
  apply H.list_prod_mem
  intro g hg
  simp only [List.mem_map] at hg
  rcases hg with ⟨i, _, rfl⟩
  exact hα i (j i)

/-- Every entry lying in a subgroup $H$ implies `α.eval hr x ∈ H`. -/
public theorem BlockArray.eval_mem {G : Type*} [Group G] {s : ℕ} {r : Fin s → ℕ}
    (hr : ∀ i, 0 < r i) {H : Subgroup G} {α : BlockArray G r}
    (hα : ∀ i k, α.entry i k ∈ H) (x : Fin (∏ i : Fin s, r i)) :
    α.eval hr x ∈ H :=
  α.evalTuple_mem hα _

/-- Explicit list-product expansion of `BlockArray.eval`. -/
public theorem BlockArray.eval_eq_list_prod {G : Type*} [Monoid G] {s : ℕ} {r : Fin s → ℕ}
    (hr : ∀ i, 0 < r i) (α : BlockArray G r) (x : Fin (∏ i : Fin s, r i)) :
    α.eval hr x =
      ((List.finRange s).map fun i ↦ α.entry i ((mixedRadixEquiv hr).symm x i)).prod := by
  rw [BlockArray.eval, BlockArray.evalTuple]

/-- A block array $\alpha$ is a cover for a subset $J \subseteq G$ (`paper.md:69, 81`) when
every element of $J$ lies in the image of $\alpha'$. -/
public def BlockArray.IsCoverOf {G : Type*} [Monoid G] {s : ℕ} {r : Fin s → ℕ}
    (hr : ∀ i, 0 < r i) (α : BlockArray G r) (J : Set G) : Prop :=
  J ⊆ Set.range (α.eval hr)

/-- A block array $\alpha$ is a logarithmic signature for a subset $S \subseteq G$
(Definition 1, `paper.md:65-69`) when $\alpha' : \mathrm{Fin}(\prod r_i) \to G$ maps bijectively
onto $S$ (each $g \in S$ has a unique factorization $g = a_{1, j_1} \cdots a_{s, j_s}$). -/
public def BlockArray.IsLogSignatureOn {G : Type*} [Monoid G] {s : ℕ} {r : Fin s → ℕ}
    (hr : ∀ i, 0 < r i) (α : BlockArray G r) (S : Set G) : Prop :=
  Set.BijOn (α.eval hr) Set.univ S

/-- Equivalence between `BlockArray.IsLogSignatureOn` and `Set.BijOn`. -/
public theorem BlockArray.isLogSignatureOn_iff {G : Type*} [Monoid G] {s : ℕ} {r : Fin s → ℕ}
    {hr : ∀ i, 0 < r i} {α : BlockArray G r} {S : Set G} :
    α.IsLogSignatureOn hr S ↔ Set.BijOn (α.eval hr) Set.univ S := by
  rw [BlockArray.IsLogSignatureOn]

/-- Every logarithmic signature on $S$ is a cover of $S$. -/
public theorem BlockArray.IsLogSignatureOn.isCoverOf {G : Type*} [Monoid G] {s : ℕ}
    {r : Fin s → ℕ} {hr : ∀ i, 0 < r i} {α : BlockArray G r} {S : Set G}
    (hα : α.IsLogSignatureOn hr S) : α.IsCoverOf hr S := by
  intro g hg
  obtain ⟨x, -, hx⟩ := Set.BijOn.surjOn hα hg
  exact ⟨x, hx⟩

/-- A logarithmic signature on $S$ has injective evaluation map $\alpha'$. -/
public theorem BlockArray.IsLogSignatureOn.injective {G : Type*} [Monoid G] {s : ℕ}
    {r : Fin s → ℕ} {hr : ∀ i, 0 < r i} {α : BlockArray G r} {S : Set G}
    (hα : α.IsLogSignatureOn hr S) : Function.Injective (α.eval hr) :=
  fun _ _ heq ↦ Set.BijOn.injOn hα (Set.mem_univ _) (Set.mem_univ _) heq

/-- Every evaluation $\alpha'(x)$ of a logarithmic signature on $S$ lies in $S$. -/
public theorem BlockArray.IsLogSignatureOn.eval_mem {G : Type*} [Monoid G] {s : ℕ}
    {r : Fin s → ℕ} {hr : ∀ i, 0 < r i} {α : BlockArray G r} {S : Set G}
    (hα : α.IsLogSignatureOn hr S) (x : Fin (∏ i : Fin s, r i)) :
    α.eval hr x ∈ S :=
  Set.BijOn.mapsTo hα (Set.mem_univ x)

/-- The equivalence $\mathrm{Fin}(\prod r_i) \simeq S$ induced by a logarithmic signature on $S$,
providing the inverse mapping $\beta^{-1}$ used in Step 11 (`paper.md:105`). -/
public noncomputable def BlockArray.IsLogSignatureOn.equiv {G : Type*} [Monoid G] {s : ℕ}
    {r : Fin s → ℕ} {hr : ∀ i, 0 < r i} {α : BlockArray G r} {S : Set G}
    (hα : α.IsLogSignatureOn hr S) : Fin (∏ i : Fin s, r i) ≃ S :=
  Equiv.ofBijective (fun x ↦ ⟨α.eval hr x, hα.eval_mem x⟩)
    ⟨fun _ _ h ↦ hα.injective (congrArg Subtype.val h),
      fun y ↦ by
        obtain ⟨x, -, hx⟩ := Set.BijOn.surjOn hα y.2
        exact ⟨x, Subtype.ext hx⟩⟩

@[simp]
public theorem BlockArray.IsLogSignatureOn.equiv_symm_eval {G : Type*} [Monoid G] {s : ℕ}
    {r : Fin s → ℕ} {hr : ∀ i, 0 < r i} {α : BlockArray G r} {S : Set G}
    (hα : α.IsLogSignatureOn hr S) (x : Fin (∏ i : Fin s, r i)) :
    hα.equiv.symm ⟨α.eval hr x, hα.eval_mem x⟩ = x :=
  hα.equiv.symm_apply_apply x

end BlockArrays

section GenericMST3

/-- A generic MST3 cryptosystem key instance over a group $G$ with center $Z = Z(G)$
(Steps 1–5, `paper.md:79-87`). -/
public structure MST3System (G : Type*) [Group G] {s : ℕ} (r : Fin s → ℕ) where
  /-- Positivity of block sizes $r_i > 0$. -/
  hr : ∀ i, 0 < r i
  /-- Step 1: tame logarithmic signature $\beta = (b_{ij})$ for the center $Z(G)$. -/
  beta : BlockArray G r
  /-- All entries of $\beta$ lie in the center $Z(G)$. -/
  beta_mem_center : ∀ i k, beta.entry i k ∈ Subgroup.center G
  /-- $\beta$ is a logarithmic signature for $Z(G)$. -/
  beta_isLogSig : beta.IsLogSignatureOn hr (Subgroup.center G : Set G)
  /-- Step 2: random cover $\alpha = (a_{ij})$ of the same type as $\beta$. -/
  alpha : BlockArray G r
  /-- All entries of $\alpha$ lie outside the center $Z(G)$. -/
  alpha_not_mem_center : ∀ i k, alpha.entry i k ∉ Subgroup.center G
  /-- Step 3: masking elements $t_0, t_1, \dots, t_s \in G \setminus Z(G)$. -/
  t : Fin (s + 1) → G
  /-- All $t_i$ lie outside the center $Z(G)$. -/
  t_not_mem_center : ∀ i, t i ∉ Subgroup.center G
  /-- Step 4: group homomorphism $f : G \to Z(G)$. -/
  f : G →* Subgroup.center G

variable {G : Type*} [Group G] {s : ℕ} {r : Fin s → ℕ}

/-- Step 5 (`paper.md:86`): the public block array
$\gamma = (h_{ij})$ with $h_{ij} = t_{i-1}^{-1} f(a_{ij}) b_{ij} t_i$. -/
public def MST3System.gamma (sys : MST3System G r) : BlockArray G r where
  entry i k :=
    (sys.t i.castSucc)⁻¹ * (sys.f (sys.alpha.entry i k) : G) *
      sys.beta.entry i k * sys.t i.succ

private lemma telescoping_center_prod :
    ∀ {n : ℕ} (t : Fin (n + 1) → G) (u v : Fin n → G),
      (∀ i, u i ∈ Subgroup.center G) →
      (∀ i, v i ∈ Subgroup.center G) →
      ((List.finRange n).map fun i ↦ (t i.castSucc)⁻¹ * u i * v i * t i.succ).prod =
        (t 0)⁻¹ * ((List.finRange n).map u).prod * ((List.finRange n).map v).prod *
          t (Fin.last n)
  | 0, t, _, _, _, _ => by
    simp [Fin.last]
  | n + 1, t, u, v, hu, hv => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons,
      List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    simp only [List.map_map, Function.comp_def]
    have hih :=
      telescoping_center_prod (fun i : Fin (n + 1) ↦ t i.succ)
        (fun i : Fin n ↦ u i.succ) (fun i : Fin n ↦ v i.succ)
        (fun i ↦ hu i.succ) (fun i ↦ hv i.succ)
    have htail :
        ((List.finRange n).map fun x : Fin n ↦
          (t x.succ.castSucc)⁻¹ * u x.succ * v x.succ * t x.succ.succ).prod =
        (t (0 : Fin (n + 1)).succ)⁻¹ *
          ((List.finRange n).map fun x : Fin n ↦ u x.succ).prod *
          ((List.finRange n).map fun x : Fin n ↦ v x.succ).prod *
          t (Fin.last (n + 1)) := by
      simpa only [Fin.castSucc_succ, Fin.succ_last] using hih
    rw [htail]
    have hcomm_v0 :
        v 0 * ((List.finRange n).map fun x : Fin n ↦ u x.succ).prod =
          ((List.finRange n).map fun x : Fin n ↦ u x.succ).prod * v 0 :=
      (Subgroup.mem_center_iff.mp (hv 0) _).symm
    have h0succ : (0 : Fin (n + 1)).succ = (0 : Fin (n + 1)).succ := rfl
    calc
      (t (0 : Fin (n + 1)).castSucc)⁻¹ * u 0 * v 0 * t (0 : Fin (n + 1)).succ *
          ((t (0 : Fin (n + 1)).succ)⁻¹ *
            ((List.finRange n).map fun x : Fin n ↦ u x.succ).prod *
            ((List.finRange n).map fun x : Fin n ↦ v x.succ).prod *
            t (Fin.last (n + 1)))
          = (t 0)⁻¹ * u 0 * (v 0 * (t (0 : Fin (n + 1)).succ * (t (0 : Fin (n + 1)).succ)⁻¹)) *
              ((List.finRange n).map fun x : Fin n ↦ u x.succ).prod *
              ((List.finRange n).map fun x : Fin n ↦ v x.succ).prod *
              t (Fin.last (n + 1)) := by simp [mul_assoc]
      _ = (t 0)⁻¹ * u 0 * (v 0 * ((List.finRange n).map fun x : Fin n ↦ u x.succ).prod) *
            ((List.finRange n).map fun x : Fin n ↦ v x.succ).prod *
            t (Fin.last (n + 1)) := by simp [mul_assoc]
      _ = (t 0)⁻¹ * (u 0 * ((List.finRange n).map fun x : Fin n ↦ u x.succ).prod) *
            (v 0 * ((List.finRange n).map fun x : Fin n ↦ v x.succ).prod) *
            t (Fin.last (n + 1)) := by rw [hcomm_v0]; simp [mul_assoc]

/-- Steps 7 and 10 telescoping identity (`paper.md:91, 100-101`):
$\gamma'(R) = t_0^{-1} f(\alpha'(R)) \beta'(R) t_s$. -/
public theorem MST3System.eval_gamma_eq (sys : MST3System G r)
    (R : Fin (∏ i : Fin s, r i)) :
    sys.gamma.eval sys.hr R =
      (sys.t 0)⁻¹ * (sys.f (sys.alpha.eval sys.hr R) : G) *
        sys.beta.eval sys.hr R * sys.t (Fin.last s) := by
  let j := (mixedRadixEquiv sys.hr).symm R
  change ((List.finRange s).map fun i ↦
      (sys.t i.castSucc)⁻¹ * (sys.f (sys.alpha.entry i (j i)) : G) *
        sys.beta.entry i (j i) * sys.t i.succ).prod = _
  rw [telescoping_center_prod sys.t
    (fun i ↦ (sys.f (sys.alpha.entry i (j i)) : G))
    (fun i ↦ sys.beta.entry i (j i))
    (fun i ↦ (sys.f _).2)
    (fun i ↦ sys.beta_mem_center i (j i))]
  have hfprod :
      ((List.finRange s).map fun i ↦ (sys.f (sys.alpha.entry i (j i)) : G)).prod =
        (sys.f (sys.alpha.eval sys.hr R) : G) := by
    have hmap :
        ((List.finRange s).map fun i ↦ (sys.f (sys.alpha.entry i (j i)) : G)) =
          ((List.finRange s).map fun i ↦ sys.alpha.entry i (j i)).map
            ((Subgroup.center G).subtype.comp sys.f) := by
      rw [List.map_map]
      rfl
    rw [hmap, ← map_list_prod]
    rfl
  rw [hfprod]
  rfl

/-- Commuted Step 10 identity (`paper.md:101`):
$\gamma'(R) = \beta'(R) t_0^{-1} f(\alpha'(R)) t_s$. -/
public theorem MST3System.eval_gamma_eq_beta_mul (sys : MST3System G r)
    (R : Fin (∏ i : Fin s, r i)) :
    sys.gamma.eval sys.hr R =
      sys.beta.eval sys.hr R * (sys.t 0)⁻¹ *
        (sys.f (sys.alpha.eval sys.hr R) : G) * sys.t (Fin.last s) := by
  rw [sys.eval_gamma_eq R]
  have hbeta_center : sys.beta.eval sys.hr R ∈ Subgroup.center G :=
    sys.beta.eval_mem sys.hr sys.beta_mem_center R
  have hcomm := Subgroup.mem_center_iff.mp hbeta_center
    ((sys.t 0)⁻¹ * (sys.f (sys.alpha.eval sys.hr R) : G))
  calc
    (sys.t 0)⁻¹ * (sys.f (sys.alpha.eval sys.hr R) : G) *
        sys.beta.eval sys.hr R * sys.t (Fin.last s)
        = ((sys.t 0)⁻¹ * (sys.f (sys.alpha.eval sys.hr R) : G) *
            sys.beta.eval sys.hr R) * sys.t (Fin.last s) := rfl
    _ = (sys.beta.eval sys.hr R *
          ((sys.t 0)⁻¹ * (sys.f (sys.alpha.eval sys.hr R) : G))) * sys.t (Fin.last s) := by
          rw [hcomm]
    _ = sys.beta.eval sys.hr R * (sys.t 0)⁻¹ *
          (sys.f (sys.alpha.eval sys.hr R) : G) * sys.t (Fin.last s) := by
          simp [mul_assoc]

/-- Steps 6–8 encryption (`paper.md:90-92`): maps randomness $R$ and message $x$ to
$(y_1, y_2) = (\alpha'(R) \cdot x,\; \gamma'(R))$. -/
public def MST3System.encrypt (sys : MST3System G r)
    (R : Fin (∏ i : Fin s, r i)) (x : G) : G × G :=
  (sys.alpha.eval sys.hr R * x, sys.gamma.eval sys.hr R)

/-- Step 9 decryption expression (`paper.md:96`):
$y_2 \cdot t_s^{-1} \cdot f(y_1)^{-1} \cdot t_0$. -/
public def MST3System.step9 (sys : MST3System G r) (ct : G × G) : G :=
  ct.2 * (sys.t (Fin.last s))⁻¹ * ((sys.f ct.1 : G)⁻¹) * sys.t 0

/-- Exact evaluation of Step 9 on any encrypted ciphertext (`paper.md:96-103`):
$y_2 t_s^{-1} f(y_1)^{-1} t_0 = \beta'(R) \cdot f(x)^{-1}$. -/
public theorem MST3System.step9_encrypt_eq (sys : MST3System G r)
    (R : Fin (∏ i : Fin s, r i)) (x : G) :
    sys.step9 (sys.encrypt R x) = sys.beta.eval sys.hr R * ((sys.f x : G)⁻¹) := by
  simp only [MST3System.step9, MST3System.encrypt, sys.eval_gamma_eq_beta_mul R,
    map_mul, Subgroup.coe_mul, mul_inv_rev]
  have hcomm_fx :
      (sys.f (sys.alpha.eval sys.hr R) : G) * (sys.f x : G)⁻¹ =
        (sys.f x : G)⁻¹ * (sys.f (sys.alpha.eval sys.hr R) : G) :=
    Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (sys.f x).2) _
  have hcomm_t0 :
      (sys.t 0)⁻¹ * (sys.f x : G)⁻¹ = (sys.f x : G)⁻¹ * (sys.t 0)⁻¹ :=
    Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (sys.f x).2) _
  calc
    sys.beta.eval sys.hr R * (sys.t 0)⁻¹ * (sys.f (sys.alpha.eval sys.hr R) : G) *
        sys.t (Fin.last s) * (sys.t (Fin.last s))⁻¹ *
        ((sys.f x : G)⁻¹ * (sys.f (sys.alpha.eval sys.hr R) : G)⁻¹) * sys.t 0
        = sys.beta.eval sys.hr R * (sys.t 0)⁻¹ *
            ((sys.f (sys.alpha.eval sys.hr R) : G) * (sys.f x : G)⁻¹) *
            (sys.f (sys.alpha.eval sys.hr R) : G)⁻¹ * sys.t 0 := by simp [mul_assoc]
    _ = sys.beta.eval sys.hr R * ((sys.t 0)⁻¹ * (sys.f x : G)⁻¹) *
          ((sys.f (sys.alpha.eval sys.hr R) : G) * (sys.f (sys.alpha.eval sys.hr R) : G)⁻¹) *
          sys.t 0 := by rw [hcomm_fx]; simp [mul_assoc]
    _ = sys.beta.eval sys.hr R * ((sys.f x : G)⁻¹ * (sys.t 0)⁻¹) * sys.t 0 := by
          rw [hcomm_t0, mul_inv_cancel, mul_one]
    _ = sys.beta.eval sys.hr R * (sys.f x : G)⁻¹ := by simp [mul_assoc]

/-- Steps 11–12 decryption (`paper.md:105-106`): recover $R = \beta^{-1}(z)$ when $z \in Z(G)$
and compute $x = \alpha'(R)^{-1} \cdot y_1$. -/
public noncomputable def MST3System.decrypt (sys : MST3System G r) (ct : G × G)
    (hz : sys.step9 ct ∈ Subgroup.center G) : Fin (∏ i : Fin s, r i) × G :=
  let R := sys.beta_isLogSig.equiv.symm ⟨sys.step9 ct, hz⟩
  (R, (sys.alpha.eval sys.hr R)⁻¹ * ct.1)

/-- Repaired generic MST3 decryption correctness (Steps 9–12, `paper.md:96-106`):
when $f(x) = 1$ (in particular when $Z(G) \le \ker f$ and $x \in Z(G)$), decryption recovers
both the randomness $R$ and the plaintext $x$ identically. -/
public theorem MST3System.decrypt_encrypt (sys : MST3System G r)
    (R : Fin (∏ i : Fin s, r i)) (x : G) (hfx : sys.f x = 1) :
    ∃ hz : sys.step9 (sys.encrypt R x) ∈ Subgroup.center G,
      sys.decrypt (sys.encrypt R x) hz = (R, x) := by
  have h9 : sys.step9 (sys.encrypt R x) = sys.beta.eval sys.hr R := by
    rw [sys.step9_encrypt_eq, hfx, OneMemClass.coe_one, inv_one, mul_one]
  have hz : sys.step9 (sys.encrypt R x) ∈ Subgroup.center G :=
    h9 ▸ sys.beta.eval_mem sys.hr sys.beta_mem_center R
  refine ⟨hz, ?_⟩
  simp only [MST3System.decrypt]
  have hsub : (⟨sys.step9 (sys.encrypt R x), hz⟩ : (Subgroup.center G : Set G)) =
      ⟨sys.beta.eval sys.hr R, Set.BijOn.mapsTo sys.beta_isLogSig (Set.mem_univ R)⟩ :=
    Subtype.ext h9
  have hR : sys.beta_isLogSig.equiv.symm ⟨sys.step9 (sys.encrypt R x), hz⟩ = R := by
    rw [hsub]
    exact sys.beta_isLogSig.equiv_symm_eval R
  rw [hR]
  simp [MST3System.encrypt]

/-- Corollary under the standard MST3 hypothesis $Z(G) \le \ker f$ and $x \in Z(G)$. -/
public theorem MST3System.decrypt_encrypt_of_center_le_ker (sys : MST3System G r)
    (hker : Subgroup.center G ≤ sys.f.ker)
    (R : Fin (∏ i : Fin s, r i)) {x : G} (hx : x ∈ Subgroup.center G) :
    ∃ hz : sys.step9 (sys.encrypt R x) ∈ Subgroup.center G,
      sys.decrypt (sys.encrypt R x) hz = (R, x) :=
  sys.decrypt_encrypt R x (hker hx)

/-! ### Counterexample (Step 4 / Step 10 without $Z(G) \le \ker f$) & Non-Vacuity -/

private abbrev CounterG := Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)

private lemma mem_center_counterG_iff (g : CounterG) :
    g ∈ Subgroup.center CounterG ↔ g.1 = 1 := by
  constructor
  · intro hg
    rw [Subgroup.mem_center_iff] at hg
    have h1 : g.1 * Equiv.swap (0 : Fin 3) 1 = Equiv.swap (0 : Fin 3) 1 * g.1 :=
      (congrArg Prod.fst (hg (Equiv.swap 0 1, 1))).symm
    have h2 : g.1 * Equiv.swap (0 : Fin 3) 2 = Equiv.swap (0 : Fin 3) 2 * g.1 :=
      (congrArg Prod.fst (hg (Equiv.swap 0 2, 1))).symm
    have h_all : ∀ σ : Equiv.Perm (Fin 3),
        σ * Equiv.swap 0 1 = Equiv.swap 0 1 * σ →
        σ * Equiv.swap 0 2 = Equiv.swap 0 2 * σ →
        σ = 1 := by decide
    exact h_all g.1 h1 h2
  · intro h1
    rw [Subgroup.mem_center_iff]
    intro x
    exact Prod.ext (by simp [h1]) (mul_comm _ _)

/-- Counterexample (`paper.md:84, 96-103`): without the unstated MST3 hypothesis
$Z(G) \le \ker f$, there exist a finite nonabelian group $G$ with nontrivial center $Z(G)$, a
valid `MST3System` satisfying Steps 1–5, a message $x \in Z(G)$, and randomness $R$ for which
Step 9 yields $y_2 t_s^{-1} f(y_1)^{-1} t_0 \ne \beta'(R)$. -/
public theorem refute_mst3_step9_without_ker_cond :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G)
      (r : Fin 1 → ℕ) (sys : MST3System G r)
      (R : Fin (∏ i : Fin 1, r i)) (x : G),
      (∃ a b : G, a * b ≠ b * a) ∧
      x ∈ Subgroup.center G ∧
      sys.step9 (sys.encrypt R x) ≠ sys.beta.eval sys.hr R := by
  let r : Fin 1 → ℕ := ![2]
  have hr : ∀ i : Fin 1, 0 < r i := fun i ↦ by fin_cases i; decide
  let genZ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let beta : BlockArray CounterG r :=
    ⟨fun _ k ↦ if k.val = 0 then (1, 1) else (1, genZ)⟩
  let swap01 : CounterG := (Equiv.swap (0 : Fin 3) 1, 1)
  have hswap_not_center : swap01 ∉ Subgroup.center CounterG := by
    rw [mem_center_counterG_iff]
    decide
  let alpha : BlockArray CounterG r := ⟨fun _ _ ↦ swap01⟩
  let t : Fin 2 → CounterG := fun _ ↦ swap01
  let f : CounterG →* Subgroup.center CounterG :=
    { toFun := fun g ↦ ⟨(1, g.2), (mem_center_counterG_iff _).mpr rfl⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ by
        ext <;> simp }
  have hbeta_mem : ∀ i k, beta.entry i k ∈ Subgroup.center CounterG := by
    intro i k
    fin_cases i
    rw [mem_center_counterG_iff]
    dsimp only [beta]
    split_ifs <;> rfl
  have hbeta_eval : ∀ x : Fin (∏ i : Fin 1, r i),
      beta.eval hr x = if x.val = 0 then (1, 1) else (1, genZ) := by
    intro x
    have hx_lt : x.val < 2 := by simpa [r] using x.isLt
    have hinv : ((mixedRadixEquiv hr).symm x 0).val = x.val := by
      have hval := mixedRadixEquiv_val hr ((mixedRadixEquiv hr).symm x)
      rw [Equiv.apply_symm_apply, Fin.sum_univ_one, mixedRadixPlace_zero, mul_one] at hval
      exact hval.symm
    change ((List.finRange 1).map fun i ↦ beta.entry i ((mixedRadixEquiv hr).symm x i)).prod = _
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, beta, hinv]
  have hbeta_sig : beta.IsLogSignatureOn hr (Subgroup.center CounterG : Set CounterG) := by
    refine ⟨fun x _ ↦ beta.eval_mem hr hbeta_mem x, ?_, ?_⟩
    · intro x₁ _ x₂ _ heq
      rw [hbeta_eval, hbeta_eval] at heq
      have h1 : x₁.val < 2 := by simpa [r] using x₁.isLt
      have h2 : x₂.val < 2 := by simpa [r] using x₂.isLt
      ext
      by_cases hx1 : x₁.val = 0 <;> by_cases hx2 : x₂.val = 0
      · omega
      · simp only [hx1, hx2, ite_true, ite_false] at heq
        have : (1 : Multiplicative (ZMod 2)) = genZ := congrArg Prod.snd heq
        exact absurd this (by decide)
      · simp only [hx1, hx2, ite_true, ite_false] at heq
        have : genZ = (1 : Multiplicative (ZMod 2)) := congrArg Prod.snd heq
        exact absurd this (by decide)
      · omega
    · intro g hg
      rw [SetLike.mem_coe, mem_center_counterG_iff] at hg
      have hcase : g.2 = 1 ∨ g.2 = genZ := by
        have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases hz (Multiplicative.toAdd g.2) with h0 | h1
        · left; exact Equiv.injective Multiplicative.toAdd h0
        · right; exact Equiv.injective Multiplicative.toAdd h1
      rcases hcase with hg2 | hg2
      · refine ⟨⟨0, by simp [r]⟩, Set.mem_univ _, ?_⟩
        rw [hbeta_eval]
        exact Prod.ext hg.symm hg2.symm
      · refine ⟨⟨1, by simp [r]⟩, Set.mem_univ _, ?_⟩
        rw [hbeta_eval]
        exact Prod.ext hg.symm hg2.symm
  let sys : MST3System CounterG r :=
    { hr := hr
      beta := beta
      beta_mem_center := hbeta_mem
      beta_isLogSig := hbeta_sig
      alpha := alpha
      alpha_not_mem_center := fun _ _ ↦ hswap_not_center
      t := t
      t_not_mem_center := fun _ ↦ hswap_not_center
      f := f }
  refine ⟨CounterG, inferInstance, inferInstance, r, sys, ⟨0, by simp [r]⟩, (1, genZ),
    ?_, (mem_center_counterG_iff _).mpr rfl, ?_⟩
  · refine ⟨(Equiv.swap 0 1, 1), (Equiv.swap 0 2, 1), ?_⟩
    decide
  · rw [sys.step9_encrypt_eq]
    intro heq
    have hinv : ((sys.f (1, genZ) : CounterG)⁻¹) = 1 :=
      mul_left_cancel (by simpa only [mul_one] using heq)
    have hfx : (sys.f (1, genZ) : CounterG) = 1 := inv_eq_one.mp hinv
    have h2 : genZ = 1 := congrArg Prod.snd hfx
    exact absurd h2 (by decide)

private lemma mem_center_dihedral4_iff (g : DihedralGroup 4) :
    g ∈ Subgroup.center (DihedralGroup 4) ↔ g = .r 0 ∨ g = .r 2 := by
  constructor
  · intro hg
    rw [Subgroup.mem_center_iff] at hg
    have h1 := (hg (.r 1)).symm
    have h2 := (hg (.sr 0)).symm
    have hall : ∀ x : DihedralGroup 4,
        x * .r 1 = .r 1 * x → x * .sr 0 = .sr 0 * x → x = .r 0 ∨ x = .r 2 := by decide
    exact hall g h1 h2
  · intro hg
    rw [Subgroup.mem_center_iff]
    intro y
    have hall : ∀ x y : DihedralGroup 4,
        (x = .r 0 ∨ x = .r 2) → y * x = x * y := by decide
    exact hall g y hg

/-- Unconditional intended-domain non-vacuity witness for repaired generic MST3 on the
nonabelian group $D_4$ (order $8$, nontrivial center $Z(D_4) = \{1, r^2\}$ of order $2$,
homomorphism $f : D_4 \to Z(D_4)$ with $Z(D_4) \le \ker f$). -/
public theorem mst3_dihedral4_witness :
    ∃ (r : Fin 1 → ℕ) (sys : MST3System (DihedralGroup 4) r),
      (∃ a b : DihedralGroup 4, a * b ≠ b * a) ∧
      Subgroup.center (DihedralGroup 4) ≤ sys.f.ker := by
  let r : Fin 1 → ℕ := ![2]
  have hr : ∀ i : Fin 1, 0 < r i := fun i ↦ by fin_cases i; decide
  let beta : BlockArray (DihedralGroup 4) r :=
    ⟨fun _ k ↦ if k.val = 0 then .r 0 else .r 2⟩
  have hbeta_mem : ∀ i k, beta.entry i k ∈ Subgroup.center (DihedralGroup 4) := by
    intro i k
    fin_cases i
    rw [mem_center_dihedral4_iff]
    dsimp only [beta]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hbeta_eval : ∀ x : Fin (∏ i : Fin 1, r i),
      beta.eval hr x = if x.val = 0 then .r 0 else .r 2 := by
    intro x
    have hinv : ((mixedRadixEquiv hr).symm x 0).val = x.val := by
      have hval := mixedRadixEquiv_val hr ((mixedRadixEquiv hr).symm x)
      rw [Equiv.apply_symm_apply, Fin.sum_univ_one, mixedRadixPlace_zero, mul_one] at hval
      exact hval.symm
    change ((List.finRange 1).map fun i ↦ beta.entry i ((mixedRadixEquiv hr).symm x i)).prod = _
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, beta, hinv]
  have hbeta_sig :
      beta.IsLogSignatureOn hr (Subgroup.center (DihedralGroup 4) : Set (DihedralGroup 4)) := by
    refine ⟨fun x _ ↦ beta.eval_mem hr hbeta_mem x, ?_, ?_⟩
    · intro x₁ _ x₂ _ heq
      rw [hbeta_eval, hbeta_eval] at heq
      have h1 : x₁.val < 2 := by simpa [r] using x₁.isLt
      have h2 : x₂.val < 2 := by simpa [r] using x₂.isLt
      ext
      by_cases hx1 : x₁.val = 0 <;> by_cases hx2 : x₂.val = 0
      · omega
      · simp only [hx1, hx2, ite_true, ite_false] at heq
        exact absurd heq (by decide)
      · simp only [hx1, hx2, ite_true, ite_false] at heq
        exact absurd heq (by decide)
      · omega
    · intro g hg
      rw [SetLike.mem_coe, mem_center_dihedral4_iff] at hg
      rcases hg with rfl | rfl
      · exact ⟨⟨0, by simp [r]⟩, Set.mem_univ _, by rw [hbeta_eval]; rfl⟩
      · exact ⟨⟨1, by simp [r]⟩, Set.mem_univ _, by rw [hbeta_eval]; rfl⟩
  have hr1_not_center : (DihedralGroup.r 1 : DihedralGroup 4) ∉ Subgroup.center (DihedralGroup 4)
    := by
    rw [mem_center_dihedral4_iff]
    decide
  let f : DihedralGroup 4 →* Subgroup.center (DihedralGroup 4) :=
    { toFun := fun g ↦
        match g with
        | .r _ => ⟨.r 0, (mem_center_dihedral4_iff _).mpr (Or.inl rfl)⟩
        | .sr _ => ⟨.r 2, (mem_center_dihedral4_iff _).mpr (Or.inr rfl)⟩
      map_one' := rfl
      map_mul' := fun x y ↦ by
        apply Subtype.ext
        cases x <;> cases y <;> rfl }
  let sys : MST3System (DihedralGroup 4) r :=
    { hr := hr
      beta := beta
      beta_mem_center := hbeta_mem
      beta_isLogSig := hbeta_sig
      alpha := ⟨fun _ _ ↦ .r 1⟩
      alpha_not_mem_center := fun _ _ ↦ hr1_not_center
      t := fun _ ↦ .r 1
      t_not_mem_center := fun _ ↦ hr1_not_center
      f := f }
  refine ⟨r, sys, ⟨.r 1, .sr 0, by decide⟩, ?_⟩
  intro g hg
  rw [mem_center_dihedral4_iff] at hg
  rw [MonoidHom.mem_ker]
  rcases hg with rfl | rfl <;> rfl

end GenericMST3

end Papers.arxiv_2504_07318

end
