module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuhui Zhang, Jian Zhou, "A Formula for
   Connected Bosonic \(n\)-Point Functions for the BKP Hierarchy", arXiv:2506.00451 (v1),
   https://arxiv.org/abs/2506.00451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_00451.Defs

/-!
# Combinatorial Lemma for BKP Connected $n$-Point Equivalence

This module formalizes the abstract inductive combinatorial identity underlying the BKP connected
$n$-point equivalence (`Lemma \ref{GEQ}` / `\ref{GNCi}` and Appendix `\ref{Proof}`) from
`Zhang_Type_B.tex` (`arXiv:2506.00451v1`).

## Main declarations

* `Papers.«arxiv-2506.00451».fComb`, `Papers.«arxiv-2506.00451».gComb`:
  abstract algebraic kernels in `s`, `t`, and off-diagonal skew-pair function `q`.
* `Papers.«arxiv-2506.00451».combW`, `Papers.«arxiv-2506.00451».combZ`,
  `Papers.«arxiv-2506.00451».combZTilde`, `Papers.«arxiv-2506.00451».combF`:
  signed $S_k'$ cycle sums and auxiliary inductive sum $F$.
* `Papers.«arxiv-2506.00451».OffDiagCompat`:
  off-diagonal-only condition $q(a,b) + q(b,a) = -1$ on distinct pair indices $i \neq j$.
* `Papers.«arxiv-2506.00451».lemma_GEQ_abstract`:
  inductive proof of $W = 2^k Z$ over any commutative ring in which $2$ is a unit.

## Source correspondence

* `Zhang_Type_B.tex` (`arXiv:2506.00451v1`), `Lemma \ref{GEQ}`,
  equation `\eqref{GNC}`, and Appendix `\ref{Proof}` (`\eqref{IW}`--`\eqref{HG}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_00451

open Equiv

/-! ### Permutation and Subset Splitting Equivalences -/

section PermEquivs

/-- Permutation of `Fin (m + 1)` sending `0 ↦ p` and `i.succ ↦ p.succAbove i`. -/
def finInsertZeroPerm {m : ℕ} (p : Fin (m + 1)) : Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.cases p p.succAbove)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ by
      cases a using Fin.cases with
      | zero => cases b using Fin.cases with
        | zero => rfl | succ j => exact absurd h (Fin.succAbove_ne p j).symm
      | succ i => cases b using Fin.cases with
        | zero => exact absurd h (Fin.succAbove_ne p i)
        | succ j => exact congrArg Fin.succ (Fin.succAbove_right_injective h), rfl⟩)
@[simp, grind =] lemma finInsertZeroPerm_zero {m : ℕ} (p : Fin (m + 1)) :
    finInsertZeroPerm p 0 = p := by simp [finInsertZeroPerm]
@[simp, grind =] lemma finInsertZeroPerm_succ {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    finInsertZeroPerm p i.succ = p.succAbove i := by simp [finInsertZeroPerm]
@[simp, grind =] lemma finInsertZeroPerm_symm_self {m : ℕ} (p : Fin (m + 1)) :
    (finInsertZeroPerm p)⁻¹ p = 0 :=
  (finInsertZeroPerm p).symm_apply_eq.mpr (finInsertZeroPerm_zero p).symm
@[simp, grind =] lemma finInsertZeroPerm_symm_succAbove {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    (finInsertZeroPerm p)⁻¹ (p.succAbove i) = i.succ :=
  (finInsertZeroPerm p).symm_apply_eq.mpr (finInsertZeroPerm_succ p i).symm

/-- Canonical equivalence `SnPrime (m + 1) ≃ Perm (Fin m)`. -/
def snPrimeSuccEquivPerm (m : ℕ) : SnPrime (m + 1) ≃ Perm (Fin m) where
  toFun σ := (Equiv.Perm.decomposeFin σ.1).2
  invFun τ := ⟨Equiv.Perm.decomposeFin.symm (0, τ), by
    rw [mem_SnPrime_iff, Equiv.Perm.decomposeFin_symm_apply_zero]⟩
  left_inv σ := by
    ext1
    have h0 : (Equiv.Perm.decomposeFin σ.1).1 = 0 := by
      have hzero := congrArg (fun π : Perm (Fin (m + 1)) ↦ π 0)
        (Equiv.Perm.decomposeFin.symm_apply_apply σ.1)
      rw [Equiv.Perm.decomposeFin_symm_apply_zero] at hzero
      exact hzero.trans (mem_SnPrime_iff.mp σ.2)
    calc Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin σ.1).2)
        = Equiv.Perm.decomposeFin.symm (Equiv.Perm.decomposeFin σ.1) :=
            congrArg _ (Prod.ext h0.symm rfl)
      _ = σ.1 := Equiv.Perm.decomposeFin.symm_apply_apply σ.1
  right_inv τ := by simp
@[simp, grind =] lemma snPrimeSuccEquivPerm_symm_zero {m : ℕ} (τ : Perm (Fin m)) :
    ((snPrimeSuccEquivPerm m).symm τ).1 0 = 0 := by simp [snPrimeSuccEquivPerm]
@[simp, grind =] lemma snPrimeSuccEquivPerm_symm_succ {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) :
    ((snPrimeSuccEquivPerm m).symm τ).1 i.succ = (τ i).succ := by
  simp [snPrimeSuccEquivPerm, Equiv.Perm.decomposeFin_symm_apply_succ]
@[simp, grind =] lemma snPrimeSuccEquivPerm_apply_succ {m : ℕ} (σ : SnPrime (m + 1)) (i : Fin m) :
    ((snPrimeSuccEquivPerm m σ) i).succ = σ.1 i.succ := by
  have h := congrArg (fun x : SnPrime (m + 1) ↦ x.1 i.succ)
    ((snPrimeSuccEquivPerm m).symm_apply_apply σ)
  rwa [snPrimeSuccEquivPerm_symm_succ] at h

/-- Split `Perm (Fin (m + 1))` at position `a` into `(τ a, τ')` where
`τ (a.succAbove i) = (τ a).succAbove (τ' i)`. -/
def permSplitAtEquiv {m : ℕ} (a : Fin (m + 1)) :
    Perm (Fin (m + 1)) ≃ Fin (m + 1) × Perm (Fin m) where
  toFun τ := (τ a, snPrimeSuccEquivPerm m ⟨(finInsertZeroPerm (τ a))⁻¹ * τ * finInsertZeroPerm a, by
    rw [mem_SnPrime_iff, Perm.mul_apply, Perm.mul_apply, finInsertZeroPerm_zero]
    exact finInsertZeroPerm_symm_self (τ a)⟩)
  invFun p := finInsertZeroPerm p.1 * ((snPrimeSuccEquivPerm m).symm p.2).1 *
    (finInsertZeroPerm a)⁻¹
  left_inv τ := by
    ext x; dsimp only; rw [congrArg Subtype.val ((snPrimeSuccEquivPerm m).symm_apply_apply _)]
    simp [Perm.mul_apply]
  right_inv p := by
    have h0 : (finInsertZeroPerm p.1 * ((snPrimeSuccEquivPerm m).symm p.2).1 *
        (finInsertZeroPerm a)⁻¹) a = p.1 := by simp [Perm.mul_apply]
    dsimp only; refine Prod.ext h0 ?_; simp only [h0]
    apply (snPrimeSuccEquivPerm m).symm.injective; ext1; rw [Equiv.symm_apply_apply]; group
@[simp, grind =] lemma permSplitAtEquiv_symm_apply_at {m : ℕ} (a l : Fin (m + 1))
    (τ : Perm (Fin m)) : ((permSplitAtEquiv a).symm (l, τ)) a = l := by
  simp [permSplitAtEquiv, Perm.mul_apply]
@[simp, grind =] lemma permSplitAtEquiv_symm_apply_succAbove {m : ℕ} (a l : Fin (m + 1))
    (τ : Perm (Fin m)) (i : Fin m) :
    ((permSplitAtEquiv a).symm (l, τ)) (a.succAbove i) = l.succAbove (τ i) := by
  simp [permSplitAtEquiv, Perm.mul_apply]
private lemma strictMono_comp_succAbove_eq_of_swap {d : ℕ} {r h : Fin (d + 2)}
    {h' r' : Fin (d + 1)} (hh : r.succAbove h' = h) (hr : h.succAbove r' = r) :
    r.succAbove ∘ h'.succAbove = h.succAbove ∘ r'.succAbove := by
  refine ((Fin.strictMono_succAbove r).comp
    (Fin.strictMono_succAbove h')).range_inj_of_wellFoundedLT
    ((Fin.strictMono_succAbove h).comp (Fin.strictMono_succAbove r')) |>.mp ?_
  have mem_iff (a b : Fin (d + 2)) (c : Fin (d + 1)) (hc : a.succAbove c = b) (x : Fin (d + 2)) :
      x ∈ Set.range (a.succAbove ∘ c.succAbove) ↔ x ≠ a ∧ x ≠ b := by
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨hi ▸ Fin.succAbove_ne a _, fun hxb ↦ Fin.succAbove_ne c i
      (Fin.succAbove_right_injective (hi.trans (hxb.trans hc.symm)))⟩, fun ⟨hxa, hxb⟩ ↦ ?_⟩
    obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hxa
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (fun hy : y = c ↦ hxb (by rw [hy, hc]))
    exact ⟨j, rfl⟩
  ext x; rw [mem_iff r h h' hh, mem_iff h r r' hr, and_comm]
private lemma sum_succAbove_eq_sum_ite {R : Type*} [AddCommMonoid R] {d : ℕ}
    (r : Fin (d + 2)) (G : Fin (d + 2) → R) :
    (∑ h' : Fin (d + 1), G (r.succAbove h')) = ∑ h : Fin (d + 2), if r = h then 0 else G h := by
  have h1 : (∑ h' : Fin (d + 1), G (r.succAbove h')) = ∑ h ∈ Finset.univ.erase r, G h :=
    Finset.sum_bij (fun h' _ ↦ r.succAbove h')
      (fun h' _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne r h', Finset.mem_univ _⟩)
      (fun _ _ _ _ eq ↦ Fin.succAbove_right_injective eq)
      (fun y hy ↦ let ⟨h', hh'⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hy).1
        ⟨h', Finset.mem_univ _, hh'⟩) (fun _ _ ↦ rfl)
  rw [h1, show Finset.univ.erase r = Finset.univ.filter (fun h ↦ r ≠ h) by ext x; simp [ne_comm],
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun h _ ↦ by by_cases heq : r = h <;> simp [heq]
private lemma sum_succAbove_swap {R : Type*} [AddCommMonoid R] {d : ℕ}
    (F : Fin (d + 2) → Fin (d + 2) → R) :
    (∑ r : Fin (d + 2), ∑ h' : Fin (d + 1), F r (r.succAbove h')) =
      ∑ h : Fin (d + 2), ∑ r' : Fin (d + 1), F (h.succAbove r') h := by
  simp_rw [sum_succAbove_eq_sum_ite]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [sum_succAbove_eq_sum_ite h (fun x ↦ F x h)]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rcases eq_or_ne r h with rfl | hne <;> [rfl; simp [hne, hne.symm]]
private lemma compl_card_of_eq {m j : ℕ} {S : Finset (Fin m)} (hS : S.card = j) :
    Sᶜ.card = m - j := by have h := Finset.card_compl S; rw [Fintype.card_fin, hS] at h; exact h
private lemma orderIsoOfFin_symm_eq_of_val {m k : ℕ} {A B : Finset (Fin m)} (hA : A.card = k)
    (hB : B.card = k) (hAB : A = B) (v : A) (z : Fin k)
    (hvz : v.1 = ((B.orderIsoOfFin hB) z).1) : (A.orderIsoOfFin hA).symm v = z := by
  subst hAB; exact (A.orderIsoOfFin hA).symm_apply_eq.mpr (Subtype.ext hvz)
private def splitSubsetInv {m j : ℕ} (hj : j ≤ m)
    (x : {S : Finset (Fin m) // S.card = j} × Perm (Fin j) × Perm (Fin (m - j))) : Perm (Fin m) :=
  let eS := (x.1.1.orderIsoOfFin x.1.2).toEquiv
  let eSc := (x.1.1ᶜ.orderIsoOfFin (compl_card_of_eq x.1.2)).toEquiv
  Equiv.ofBijective (fun i : Fin m ↦
    if hi : i.1 < j then (eS (x.2.1 ⟨i.1, hi⟩)).1 else (eSc (x.2.2 ⟨i.1 - j, by omega⟩)).1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ by
      dsimp only at hab; split_ifs at hab with ha hb hb
      · have h1 := congrArg (Fin.val : Fin j → ℕ) (x.2.1.injective (eS.injective (Subtype.ext hab)))
        dsimp at h1; exact Fin.ext h1
      · have h2 := (eSc (x.2.2 ⟨b.1 - j, by omega⟩)).2
        rw [← hab] at h2; exact absurd (eS (x.2.1 ⟨a.1, ha⟩)).2 (Finset.mem_compl.mp h2)
      · have h1 := (eSc (x.2.2 ⟨a.1 - j, by omega⟩)).2
        rw [hab] at h1; exact absurd (eS (x.2.1 ⟨b.1, hb⟩)).2 (Finset.mem_compl.mp h1)
      · have h1 := congrArg (Fin.val : Fin (m - j) → ℕ)
          (x.2.2.injective (eSc.injective (Subtype.ext hab)))
        dsimp at h1; exact Fin.ext (by omega), rfl⟩)

/-- Split `Perm (Fin m)` into choosing a `j`-element subset `S` and permutations on `Fin j`
and `Fin (m - j)`. -/
def permSplitSubsetEquiv (m j : ℕ) (hj : j ≤ m) :
    Perm (Fin m) ≃ {S : Finset (Fin m) // S.card = j} × Perm (Fin j) × Perm (Fin (m - j)) where
  toFun τ :=
    let S : Finset (Fin m) := Finset.univ.image (fun r : Fin j ↦ τ ⟨r.1, lt_of_lt_of_le r.2 hj⟩)
    have hS : S.card = j := by
      rw [Finset.card_image_of_injective Finset.univ
        (f := fun r : Fin j ↦ τ ⟨r.1, lt_of_lt_of_le r.2 hj⟩)
        (fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) (τ.injective h))), Finset.card_fin]
    let eS := (S.orderIsoOfFin hS).toEquiv
    let eSc := (Sᶜ.orderIsoOfFin (compl_card_of_eq hS)).toEquiv
    let μ : Perm (Fin j) := Equiv.ofBijective (fun r ↦ eS.symm ⟨τ ⟨r.1, lt_of_lt_of_le r.2 hj⟩,
      Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ by
        have h1 := congrArg (fun x ↦ (eS x).1) h; simp only [Equiv.apply_symm_apply] at h1
        exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (τ.injective h1)), rfl⟩)
    let η : Perm (Fin (m - j)) := Equiv.ofBijective
      (fun s ↦ eSc.symm ⟨τ ⟨j + s.1, by omega⟩, by
        rw [Finset.mem_compl, Finset.mem_image]; rintro ⟨r, _, hr⟩
        have hv := congrArg (Fin.val : Fin m → ℕ) (τ.injective hr); dsimp at hv; omega⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ by
        have h1 := congrArg (fun x ↦ (eSc x).1) h; simp only [Equiv.apply_symm_apply] at h1
        have hv := congrArg (Fin.val : Fin m → ℕ) (τ.injective h1)
        dsimp at hv; exact Fin.ext (by omega), rfl⟩)
    (⟨S, hS⟩, μ, η)
  invFun := splitSubsetInv hj
  left_inv τ := by
    ext i; dsimp only [splitSubsetInv]; rw [Equiv.ofBijective_apply]
    split_ifs with hi
    · simp
    · simp [show j + (i.1 - j) = i.1 by omega]
  right_inv x := by
    rcases x with ⟨⟨S, hS⟩, μ, η⟩; dsimp only [splitSubsetInv]
    have hS' : (Finset.univ.image fun r : Fin j ↦
        (splitSubsetInv hj (⟨S, hS⟩, μ, η)) ⟨r.1, lt_of_lt_of_le r.2 hj⟩) = S := by
      ext y; simp only [splitSubsetInv, Finset.mem_image, Finset.mem_univ, Equiv.ofBijective_apply,
        Fin.is_lt, ↓reduceDIte, Fin.eta, true_and]
      exact ⟨by rintro ⟨r, hr⟩; rw [← hr]; exact (S.orderIsoOfFin hS (μ r)).2,
        fun hy ↦ ⟨μ.symm ((S.orderIsoOfFin hS).symm ⟨y, hy⟩), by simp⟩⟩
    refine Prod.ext (Subtype.ext hS') (Prod.ext ?_ ?_) <;> refine Equiv.ext fun r ↦ ?_
    · rw [Equiv.ofBijective_apply]
      exact orderIsoOfFin_symm_eq_of_val (by rw [hS']; exact hS) hS hS' _ (μ r)
        (by simp [Equiv.ofBijective_apply])
    · rw [Equiv.ofBijective_apply]
      have hSc' : (Finset.univ.image fun r : Fin j ↦
          (splitSubsetInv hj (⟨S, hS⟩, μ, η)) ⟨r.1, lt_of_lt_of_le r.2 hj⟩)ᶜ = Sᶜ := by rw [hS']
      exact orderIsoOfFin_symm_eq_of_val (by rw [hSc']; exact compl_card_of_eq hS)
        (compl_card_of_eq hS) hSc' _ (η r)
        (by simp [Equiv.ofBijective_apply, show ¬ (j + r.1 < j) by omega])

end PermEquivs

/-! ### Combinatorial Kernels, Cycle Sums, and Off-Diagonal Compatibility -/

section CombDefs

/-- Equivalence between `Bool` (`false ↦ 1`, `true ↦ -1`) and `ℤˣ`. -/
def boolSignEquiv : Bool ≃ ℤˣ where
  toFun b := if b then -1 else 1
  invFun u := if u = 1 then false else true
  left_inv b := by cases b <;> simp
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
lemma unitsInt_cast_neg {R : Type*} [Ring R] (u : ℤˣ) :
    (((-u : ℤˣ) : ℤ) : R) = -((u : ℤ) : R) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Sum over `ℤˣ` splits into `1` and `-1`. -/
lemma sum_unitsInt {R : Type*} [AddCommMonoid R] (f : ℤˣ → R) :
    (∑ u : ℤˣ, f u) = f 1 + f (-1) := by
  rw [Fintype.sum_equiv boolSignEquiv.symm f (fun b ↦ f (boolSignEquiv b)) (fun u ↦ by simp),
    Fintype.sum_bool]
  simp [boolSignEquiv, add_comm]

/-- Computable finset of permutations in `Perm (Fin k)` fixing `0`. -/
def snPrimeFinset (k : ℕ) [NeZero k] : Finset (Perm (Fin k)) :=
  Finset.univ.filter (fun σ ↦ σ 0 = 0)
@[simp, grind =] lemma mem_snPrimeFinset_iff {k : ℕ} [NeZero k] {σ : Perm (Fin k)} :
    σ ∈ snPrimeFinset k ↔ σ 0 = 0 := by simp [snPrimeFinset]

lemma sum_snPrimeFinset_eq_sum_SnPrime {R : Type*} [AddCommMonoid R] {k : ℕ} [NeZero k]
    [Fintype (SnPrime k)] (F : Perm (Fin k) → R) :
    (∑ σ ∈ snPrimeFinset k, F σ) = ∑ σ : SnPrime k, F σ.1 :=
  (Finset.sum_bij (fun (σ : SnPrime k) _ ↦ σ.1)
    (fun σ _ ↦ mem_snPrimeFinset_iff.mpr (mem_SnPrime_iff.mp σ.2))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun σ hσ ↦ ⟨⟨σ, mem_SnPrime_iff.mpr (mem_snPrimeFinset_iff.mp hσ)⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

lemma sum_snPrimeFinset_succ {R : Type*} [AddCommMonoid R] {m : ℕ}
    (F : Perm (Fin (m + 1)) → R) :
    (∑ σ ∈ snPrimeFinset (m + 1), F σ) =
      ∑ τ : Perm (Fin m), F ((snPrimeSuccEquivPerm m).symm τ).1 :=
  (Finset.sum_bij (fun τ _ ↦ ((snPrimeSuccEquivPerm m).symm τ).1)
    (fun τ _ ↦ mem_snPrimeFinset_iff.mpr (snPrimeSuccEquivPerm_symm_zero τ))
    (fun _ _ _ _ h ↦ (snPrimeSuccEquivPerm m).symm.injective (Subtype.ext h))
    (fun σ hσ ↦ ⟨snPrimeSuccEquivPerm m ⟨σ, mem_SnPrime_iff.mpr (mem_snPrimeFinset_iff.mp hσ)⟩,
      Finset.mem_univ _, congrArg Subtype.val ((snPrimeSuccEquivPerm m).symm_apply_apply _)⟩)
    (fun _ _ ↦ rfl)).symm

/-- `slotRight p ε i` equals `y_i = (p i).2` when `ε i = 1` and `x_i = (p i).1` when
`ε i = -1`, corresponding to $\xi_i^{(1-\epsilon_i)/2}(y_i)$. -/
def slotRight {α : Type*} {k : ℕ} (p : Fin k → α × α) (ε : Fin k → ℤˣ) (i : Fin k) : α :=
  if ε i = 1 then (p i).2 else (p i).1

/-- `slotLeft p ε i` equals `x_i = (p i).1` when `ε i = 1` and `y_i = (p i).2` when
`ε i = -1`, corresponding to $\xi_i^{(1-\epsilon_i)/2}(x_i)$. -/
def slotLeft {α : Type*} {k : ℕ} (p : Fin k → α × α) (ε : Fin k → ℤˣ) (i : Fin k) : α :=
  if ε i = 1 then (p i).1 else (p i).2

lemma slotRight_def {α : Type*} {k : ℕ} (p : Fin k → α × α) (ε : Fin k → ℤˣ) (i : Fin k) :
    slotRight p ε i = if ε i = 1 then (p i).2 else (p i).1 := by rfl

lemma slotLeft_def {α : Type*} {k : ℕ} (p : Fin k → α × α) (ε : Fin k → ℤˣ) (i : Fin k) :
    slotLeft p ε i = if ε i = 1 then (p i).1 else (p i).2 := by rfl
@[simp, grind =] lemma slotRight_cons_zero {α : Type*} {k : ℕ} (a : α × α) (r : Fin k → α × α)
    (ε : Fin (k + 1) → ℤˣ) :
    slotRight (Fin.cons a r) ε 0 = if ε 0 = 1 then a.2 else a.1 := by simp [slotRight_def]
@[simp, grind =] lemma slotLeft_cons_zero {α : Type*} {k : ℕ} (a : α × α) (r : Fin k → α × α)
    (ε : Fin (k + 1) → ℤˣ) :
    slotLeft (Fin.cons a r) ε 0 = if ε 0 = 1 then a.1 else a.2 := by simp [slotLeft_def]
@[simp, grind =] lemma slotRight_cons_succ {α : Type*} {k : ℕ} (a : α × α) (r : Fin k → α × α)
    (ε : Fin (k + 1) → ℤˣ) (i : Fin k) :
    slotRight (Fin.cons a r) ε i.succ = slotRight r (ε ∘ Fin.succ) i := by simp [slotRight_def]
@[simp, grind =] lemma slotLeft_cons_succ {α : Type*} {k : ℕ} (a : α × α) (r : Fin k → α × α)
    (ε : Fin (k + 1) → ℤˣ) (i : Fin k) :
    slotLeft (Fin.cons a r) ε i.succ = slotLeft r (ε ∘ Fin.succ) i := by simp [slotLeft_def]

/-- Abstract kernel $f(y, x) = 2 s(y, x) + 2 t(y) - 2 t(x) + q(y, x) - q(x, y)$. -/
def fComb {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R) (y x : α) : R :=
  2 * s y x + 2 * t y - 2 * t x + q y x - q x y

lemma fComb_def {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R)
    (y x : α) : fComb s t q y x = 2 * s y x + 2 * t y - 2 * t x + q y x - q x y := by rfl

/-- Abstract kernel $g(y, x) = s(y, x) + 2 t(y)(1 - t(x)) + q(y, x)$. -/
def gComb {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R) (y x : α) : R :=
  s y x + 2 * t y * (1 - t x) + q y x

lemma gComb_def {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R)
    (y x : α) : gComb s t q y x = s y x + 2 * t y * (1 - t x) + q y x := by rfl

lemma fComb_eq_sub_gComb {α R : Type*} [CommRing R] {s : α → α → R}
    (hs : ∀ x y, s y x = -s x y) (t : α → R) (q : α → α → R) (y x : α) :
    fComb s t q y x = gComb s t q y x - gComb s t q x y := by
  rw [fComb_def, gComb_def, gComb_def, hs x y]; ring

lemma fComb_swap {α R : Type*} [CommRing R] {s : α → α → R}
    (hs : ∀ x y, s y x = -s x y) (t : α → R) (q : α → α → R) (x y : α) :
    fComb s t q y x = -fComb s t q x y := by
  rw [fComb_eq_sub_gComb hs, fComb_eq_sub_gComb hs]; ring

/-- Skew-complementarity of `q` on a pair `(a, b)`: $q(a, b) + q(b, a) = -1$. -/
def Compat {α R : Type*} [CommRing R] (q : α → α → R) (a b : α) : Prop := q a b + q b a = -1
lemma compat_iff {α R : Type*} [CommRing R] (q : α → α → R) (a b : α) :
    Compat q a b ↔ q a b + q b a = -1 := by rfl

lemma compat_symm {α R : Type*} [CommRing R] {q : α → α → R} {a b : α} (h : Compat q a b) :
    Compat q b a := by dsimp only [Compat] at h ⊢; rw [add_comm]; exact h

lemma gComb_add_gComb {α R : Type*} [CommRing R] {s : α → α → R}
    (hs : ∀ x y, s y x = -s x y) (t : α → R) {q : α → α → R} {a b : α} (hq : Compat q a b) :
    gComb s t q a b + gComb s t q b a = -((2 * t a - 1) * (2 * t b - 1)) := by
  rw [gComb_def, gComb_def, hs b a]; dsimp only [Compat] at hq
  calc (-s b a + 2 * t a * (1 - t b) + q a b) + (s b a + 2 * t b * (1 - t a) + q b a)
      = 2 * t a * (1 - t b) + 2 * t b * (1 - t a) + (q a b + q b a) := by ring
    _ = 2 * t a * (1 - t b) + 2 * t b * (1 - t a) + (-1) := by rw [hq]
    _ = -((2 * t a - 1) * (2 * t b - 1)) := by ring

/-- Off-diagonal compatibility: $q(a, b) + q(b, a) = -1$ whenever $a, b$ belong to pairs at
distinct indices $i \neq j$. Note that no condition is imposed when $i = j$. -/
def OffDiagCompat {α R : Type*} [CommRing R] (q : α → α → R) {k : ℕ} (p : Fin k → α × α) : Prop :=
  ∀ i j : Fin k, i ≠ j →
    ∀ a ∈ ({(p i).1, (p i).2} : Set α), ∀ b ∈ ({(p j).1, (p j).2} : Set α), Compat q a b
lemma offDiagCompat_iff {α R : Type*} [CommRing R] (q : α → α → R) {k : ℕ} (p : Fin k → α × α) :
    OffDiagCompat q p ↔ ∀ i j : Fin k, i ≠ j →
      ∀ a ∈ ({(p i).1, (p i).2} : Set α), ∀ b ∈ ({(p j).1, (p j).2} : Set α), Compat q a b := by
  rfl

/-- Element-to-pair compatibility: $y$ is compatible with both components of every pair in
`rest`. -/
def ElemCompat {α R : Type*} [CommRing R] (q : α → α → R) (y : α) {m : ℕ}
    (rest : Fin m → α × α) : Prop :=
  ∀ i : Fin m, Compat q y (rest i).1 ∧ Compat q y (rest i).2

lemma offDiagCompat_comp {α R : Type*} [CommRing R] {q : α → α → R} {k m : ℕ}
    {p : Fin k → α × α} (hp : OffDiagCompat q p) {f : Fin m → Fin k}
    (hf : Function.Injective f) : OffDiagCompat q (p ∘ f) :=
  fun i j hij a ha b hb ↦ hp (f i) (f j) (fun h ↦ hij (hf h)) a ha b hb

lemma offDiagCompat_cons {α R : Type*} [CommRing R] {q : α → α → R} {m : ℕ}
    {a b : α} {rest : Fin m → α × α} (ha : ElemCompat q a rest) (hb : ElemCompat q b rest)
    (hr : OffDiagCompat q rest) : OffDiagCompat q (Fin.cons (a, b) rest) := by
  intro i j hij u hu v hv
  cases i using Fin.cases with
  | zero => cases j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j =>
      simp only [Fin.cons_zero, Fin.cons_succ, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      have := ha j; have := hb j; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> tauto
  | succ i => cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Fin.cons_succ, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      have := compat_symm (ha i).1; have := compat_symm (ha i).2
      have := compat_symm (hb i).1; have := compat_symm (hb i).2
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> assumption
    | succ j => exact hr i j (fun h ↦ hij (congrArg Fin.succ h)) u hu v hv

lemma elemCompat_of_offDiagCompat_cons_fst {α R : Type*} [CommRing R] {q : α → α → R}
    {m : ℕ} {a b : α} {rest : Fin m → α × α} (h : OffDiagCompat q (Fin.cons (a, b) rest)) :
    ElemCompat q a rest := fun i ↦
  ⟨h 0 i.succ (Fin.succ_ne_zero i).symm a (by simp) (rest i).1 (by simp),
   h 0 i.succ (Fin.succ_ne_zero i).symm a (by simp) (rest i).2 (by simp)⟩

lemma elemCompat_of_offDiagCompat_cons_snd {α R : Type*} [CommRing R] {q : α → α → R}
    {m : ℕ} {a b : α} {rest : Fin m → α × α} (h : OffDiagCompat q (Fin.cons (a, b) rest)) :
    ElemCompat q b rest := fun i ↦
  ⟨h 0 i.succ (Fin.succ_ne_zero i).symm b (by simp) (rest i).1 (by simp),
   h 0 i.succ (Fin.succ_ne_zero i).symm b (by simp) (rest i).2 (by simp)⟩

lemma elemCompat_of_offDiagCompat_succAbove {α R : Type*} [CommRing R] {q : α → α → R}
    {m : ℕ} {p : Fin (m + 1) → α × α} (hp : OffDiagCompat q p) (l : Fin (m + 1)) :
    ElemCompat q (p l).1 (p ∘ l.succAbove) ∧ ElemCompat q (p l).2 (p ∘ l.succAbove) :=
  ⟨fun i ↦ ⟨hp l (l.succAbove i) (Fin.succAbove_ne l i).symm _ (by simp) _ (by simp),
    hp l (l.succAbove i) (Fin.succAbove_ne l i).symm _ (by simp) _ (by simp)⟩,
   fun i ↦ ⟨hp l (l.succAbove i) (Fin.succAbove_ne l i).symm _ (by simp) _ (by simp),
    hp l (l.succAbove i) (Fin.succAbove_ne l i).symm _ (by simp) _ (by simp)⟩⟩

lemma elemCompat_comp {α R : Type*} [CommRing R] {q : α → α → R} {y : α} {k m : ℕ}
    {rest : Fin k → α × α} (hy : ElemCompat q y rest) (f : Fin m → Fin k) :
    ElemCompat q y (rest ∘ f) := fun i ↦ hy (f i)

/-- Signed $S_k'$ cycle sum for an arbitrary kernel `K : α → α → R`. -/
def combSum {α R : Type*} [CommRing R] {k : ℕ} [NeZero k] (K : α → α → R) (p : Fin k → α × α) : R :=
  ∑ ε : Fin k → ℤˣ, ∑ σ ∈ snPrimeFinset k,
    ∏ i : Fin k, ((ε (σ i) : ℤ) : R) * K (slotRight p ε (σ i)) (slotLeft p ε (σ (i + 1)))

lemma combSum_def {α R : Type*} [CommRing R] {k : ℕ} [NeZero k] (K : α → α → R)
    (p : Fin k → α × α) :
    combSum K p = ∑ ε : Fin k → ℤˣ, ∑ σ ∈ snPrimeFinset k,
      ∏ i : Fin k, ((ε (σ i) : ℤ) : R) * K (slotRight p ε (σ i)) (slotLeft p ε (σ (i + 1))) := by
  rfl

lemma combSum_eq_sum_SnPrime {α R : Type*} [CommRing R] {k : ℕ} [NeZero k]
    [Fintype (SnPrime k)] (K : α → α → R) (p : Fin k → α × α) :
    combSum K p = ∑ ε : Fin k → ℤˣ, ∑ σ : SnPrime k,
      ∏ i : Fin k,
        ((ε (σ.1 i) : ℤ) : R) * K (slotRight p ε (σ.1 i)) (slotLeft p ε (σ.1 (i + 1))) := by
  rw [combSum_def]; exact Finset.sum_congr rfl fun ε _ ↦ sum_snPrimeFinset_eq_sum_SnPrime _

/-- Signed $S_k'$ cycle sum $W(x_1, y_1, \ldots, x_k, y_k)$ associated to `fComb`. -/
def combW {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R)
    {k : ℕ} [NeZero k] (p : Fin k → α × α) : R := combSum (fComb s t q) p

lemma combW_def {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R)
    {k : ℕ} [NeZero k] (p : Fin k → α × α) : combW s t q p = combSum (fComb s t q) p := by rfl

/-- Signed $S_k'$ cycle sum $Z(x_1, y_1, \ldots, x_k, y_k)$ associated to `gComb`. -/
def combZ {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R)
    {k : ℕ} [NeZero k] (p : Fin k → α × α) : R := combSum (gComb s t q) p

lemma combZ_def {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R)
    {k : ℕ} [NeZero k] (p : Fin k → α × α) : combZ s t q p = combSum (gComb s t q) p := by rfl

/-- Partial cycle sum restricting $\epsilon_0 = 1$ for an arbitrary kernel `K : α → α → R`. -/
def combSumTilde {α R : Type*} [CommRing R] {k : ℕ} [NeZero k] (K : α → α → R)
    (p : Fin k → α × α) : R :=
  ∑ ε ∈ (Finset.univ : Finset (Fin k → ℤˣ)).filter (fun ε ↦ ε 0 = 1), ∑ σ ∈ snPrimeFinset k,
    ∏ i : Fin k, ((ε (σ i) : ℤ) : R) * K (slotRight p ε (σ i)) (slotLeft p ε (σ (i + 1)))

lemma combSumTilde_def {α R : Type*} [CommRing R] {k : ℕ} [NeZero k] (K : α → α → R)
    (p : Fin k → α × α) :
    combSumTilde K p =
      ∑ ε ∈ (Finset.univ : Finset (Fin k → ℤˣ)).filter (fun ε ↦ ε 0 = 1), ∑ σ ∈ snPrimeFinset k,
        ∏ i : Fin k, ((ε (σ i) : ℤ) : R) * K (slotRight p ε (σ i)) (slotLeft p ε (σ (i + 1))) := by
  rfl

/-- Partial sum $\tilde{Z}$ restricting $\epsilon_0 = 1$. -/
def combZTilde {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R)
    {k : ℕ} [NeZero k] (p : Fin k → α × α) : R := combSumTilde (gComb s t q) p

lemma combZTilde_def {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R)
    {k : ℕ} [NeZero k] (p : Fin k → α × α) :
    combZTilde s t q p = combSumTilde (gComb s t q) p := by rfl

/-- Auxiliary inductive sum $F(y_0; (x_1, y_1), \ldots, (x_m, y_m))$. -/
def combF {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R) :
    {m : ℕ} → α → (Fin m → α × α) → R
  | 0, _, _ => 0
  | _ + 1, y, rest => ∑ l,
      ((combZTilde s t q (Fin.cons ((rest l).1, y) (rest ∘ l.succAbove)) +
        combZTilde s t q (Fin.cons (y, (rest l).1) (rest ∘ l.succAbove))) * (2 * t (rest l).2 - 1) -
       (combZTilde s t q (Fin.cons ((rest l).2, y) (rest ∘ l.succAbove)) +
        combZTilde s t q (Fin.cons (y, (rest l).2) (rest ∘ l.succAbove))) * (2 * t (rest l).1 - 1))
@[simp, grind =] lemma combF_zero {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R)
    (q : α → α → R) (y : α) (rest : Fin 0 → α × α) : combF s t q y rest = 0 := by rfl

lemma combF_succ {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R)
    {n : ℕ} (y : α) (rest : Fin (n + 1) → α × α) :
    combF s t q y rest = ∑ l : Fin (n + 1),
      ((combZTilde s t q (Fin.cons ((rest l).1, y) (rest ∘ l.succAbove)) +
        combZTilde s t q (Fin.cons (y, (rest l).1) (rest ∘ l.succAbove))) * (2 * t (rest l).2 - 1) -
       (combZTilde s t q (Fin.cons ((rest l).2, y) (rest ∘ l.succAbove)) +
        combZTilde s t q (Fin.cons (y, (rest l).2) (rest ∘ l.succAbove))) *
          (2 * t (rest l).1 - 1)) := by rfl
private def combZSplit {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R)
    {n : ℕ} (j : Fin (n + 1)) (p : Fin (n + 1) → α × α) : R :=
  (-1 : R) ^ (j.1 + 1) *
    ∑ ε ∈ (Finset.univ : Finset (Fin (n + 1) → ℤˣ)).filter (fun ε ↦ ε 0 = 1),
      ∑ σ ∈ snPrimeFinset (n + 1), (∏ i : Fin (n + 1), ((ε (σ i) : ℤ) : R)) *
        ∏ i : Fin (n + 1),
          if i < j then gComb s t q (slotLeft p ε (σ (i + 1))) (slotRight p ε (σ i))
          else if i = j then (2 * t (slotRight p ε (σ i)) - 1) *
            (2 * t (slotLeft p ε (σ (i + 1))) - 1)
          else gComb s t q (slotRight p ε (σ i)) (slotLeft p ε (σ (i + 1)))
private def combH {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R)
    {d : ℕ} (y : α) (sub : Fin d → α × α) : R :=
  ∑ ε : Fin d → ℤˣ, ∑ μ : Perm (Fin d), (∏ r : Fin d, ((ε r : ℤ) : R)) *
    (∏ i : Fin d, gComb s t q (slotLeft sub ε (μ i))
      (Fin.cases y (fun j ↦ slotRight sub ε (μ j)) i.castSucc)) *
    (2 * t (Fin.cases y (fun j ↦ slotRight sub ε (μ j)) (Fin.last d)) - 1)
private def combGCal {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R)
    {d : ℕ} (sub : Fin d → α × α) (x : α) : R :=
  ∑ ε : Fin d → ℤˣ, ∑ η : Perm (Fin d), (∏ r : Fin d, ((ε r : ℤ) : R)) *
    (2 * t (if h0 : (0 : ℕ) < d then slotLeft sub ε (η ⟨0, h0⟩) else x) - 1) *
    ∏ i : Fin d, gComb s t q (slotRight sub ε (η i))
      (if hi : i.1 + 1 < d then slotLeft sub ε (η ⟨i.1 + 1, hi⟩) else x)
private def combG {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R)
    {k : ℕ} [NeZero k] (p : Fin k → α × α) : R :=
  ∑ ε : Fin k → ℤˣ, ∑ σ ∈ snPrimeFinset k,
    (∏ i : Fin k, ((ε (σ i) : ℤ) : R)) * (2 * t (slotLeft p ε (σ (1 : Fin k))) - 1) *
      (∏ i : Fin (k - 1),
        gComb s t q (slotRight p ε (σ ⟨i.1 + 1, by have := NeZero.pos k; omega⟩))
          (slotLeft p ε (σ (⟨i.1 + 1, by have := NeZero.pos k; omega⟩ + 1)))) *
      (2 * t (slotRight p ε (σ 0)) - 1)

end CombDefs

/-! ### Appendix A Inductive Proof -/

section AppendixProof
private def insertSignEquiv {m : ℕ} (l : Fin (m + 1)) :
    ℤˣ × (Fin m → ℤˣ) ≃ (Fin (m + 1) → ℤˣ) where
  toFun x := l.insertNth (α := fun _ ↦ ℤˣ) x.1 x.2
  invFun ε := (ε l, ε ∘ l.succAbove)
  left_inv x := Prod.ext (Fin.insertNth_apply_same (α := fun _ ↦ ℤˣ) l x.1 x.2)
    (funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ℤˣ) l x.1 x.2 i)
  right_inv ε := funext fun i ↦ by
    rcases eq_or_ne i l with rfl | hil
    · exact Fin.insertNth_apply_same (α := fun _ ↦ ℤˣ) _ _ _
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hil
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℤˣ) _ _ _ j
private lemma sum_units_cons {R : Type*} [AddCommMonoid R] {m : ℕ}
    (F : (Fin (m + 1) → ℤˣ) → R) :
    (∑ ε : Fin (m + 1) → ℤˣ, F ε) =
      (∑ ε' : Fin m → ℤˣ, F (Fin.cons 1 ε')) + ∑ ε' : Fin m → ℤˣ, F (Fin.cons (-1) ε') := by
  rw [Fintype.sum_equiv (insertSignEquiv (0 : Fin (m + 1))).symm F (fun x ↦ F (Fin.cons x.1 x.2))
    (fun ε ↦ by congr 1; ext i; cases i using Fin.cases <;> simp [insertSignEquiv]),
    Fintype.sum_prod_type, sum_unitsInt]
private lemma sum_units_filter_zero {R : Type*} [AddCommMonoid R] {m : ℕ}
    (F : (Fin (m + 1) → ℤˣ) → R) :
    (∑ ε ∈ (Finset.univ : Finset (Fin (m + 1) → ℤˣ)).filter (fun ε ↦ ε 0 = 1), F ε) =
      ∑ ε' : Fin m → ℤˣ, F (Fin.cons 1 ε') :=
  (Finset.sum_bij (fun ε' _ ↦ Fin.cons 1 ε')
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun _ _ _ _ hab ↦ funext fun i ↦ by simpa using congrFun hab i.succ)
    (fun ε hε ↦ ⟨ε ∘ Fin.succ, Finset.mem_univ _, funext fun i ↦ by
      cases i using Fin.cases with
      | zero => exact (Finset.mem_filter.mp hε).2.symm | succ _ => rfl⟩) (fun _ _ ↦ rfl)).symm
private lemma prod_mul_sign_perm {R : Type*} [CommRing R] {k : ℕ} (ε : Fin k → ℤˣ)
    (σ : Perm (Fin k)) (g : Fin k → R) :
    (∏ i : Fin k, ((ε (σ i) : ℤ) : R) * g i) =
      (∏ i : Fin k, ((ε i : ℤ) : R)) * ∏ i : Fin k, g i := by
  rw [Finset.prod_mul_distrib]; congr 1; exact Equiv.prod_comp σ fun i ↦ ((ε i : ℤ) : R)
private lemma combSum_one {α R : Type*} [CommRing R] (K : α → α → R) (p : Fin 1 → α × α) :
    combSum K p = K (p 0).2 (p 0).1 - K (p 0).1 (p 0).2 := by
  rw [combSum_def]
  have hsn : snPrimeFinset 1 = {1} := by ext σ; simp [snPrimeFinset, Subsingleton.elim σ 1]
  have h1 : (∑ ε : Fin 1 → ℤˣ, ∑ σ ∈ snPrimeFinset 1,
      ∏ i : Fin 1, ((ε (σ i) : ℤ) : R) * K (slotRight p ε (σ i)) (slotLeft p ε (σ (i + 1)))) =
      ∑ ε : Fin 1 → ℤˣ, ((ε 0 : ℤ) : R) * K (slotRight p ε 0) (slotLeft p ε 0) :=
    Finset.sum_congr rfl fun ε _ ↦ by rw [hsn, Finset.sum_singleton]; simp
  rw [h1, sum_units_cons, Fintype.sum_unique, Fintype.sum_unique]
  simp [slotRight_def, slotLeft_def]; ring

lemma combW_eq_two_mul_combZ_one {α R : Type*} [CommRing R] {s : α → α → R}
    (hs : ∀ x y, s y x = -s x y) (t : α → R) (q : α → α → R) (p : Fin 1 → α × α) :
    combW s t q p = 2 * combZ s t q p := by
  rw [combW_def, combZ_def, combSum_one, combSum_one, fComb_eq_sub_gComb hs,
    fComb_eq_sub_gComb hs]; ring

lemma combSum_eq_combSumTilde_sub {α R : Type*} [CommRing R] {m : ℕ} (K : α → α → R)
    (a b : α) (rest : Fin m → α × α) :
    combSum K (Fin.cons (a, b) rest) =
      combSumTilde K (Fin.cons (a, b) rest) - combSumTilde K (Fin.cons (b, a) rest) := by
  rw [combSum_def, combSumTilde_def, combSumTilde_def, sum_units_cons, sum_units_filter_zero,
    sum_units_filter_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun ε' _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [prod_mul_sign_perm, prod_mul_sign_perm]
  conv_lhs => rw [Fin.prod_univ_succ]
  conv_rhs => rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one, neg_one_mul, one_mul]
  have hR (j : Fin (m + 1)) : slotRight (Fin.cons (a, b) rest) (Fin.cons (-1) ε') j =
      slotRight (Fin.cons (b, a) rest) (Fin.cons 1 ε') j := by
    cases j using Fin.cases <;> simp [slotRight_def]
  have hL (j : Fin (m + 1)) : slotLeft (Fin.cons (a, b) rest) (Fin.cons (-1) ε') j =
      slotLeft (Fin.cons (b, a) rest) (Fin.cons 1 ε') j := by
    cases j using Fin.cases <;> simp [slotLeft_def]
  simp_rw [hR, hL]; ring
private lemma fin_castSucc_add_one {m : ℕ} (i : Fin m) :
    (i.castSucc + 1 : Fin (m + 1)) = i.succ := Fin.ext (by simp)
private lemma fin_last_add_one {m : ℕ} : (Fin.last m + 1 : Fin (m + 1)) = 0 := Fin.ext (by simp)
private lemma prod_insertNth_sign {R : Type*} [CommRing R] {m : ℕ} (l : Fin (m + 1))
    (u : ℤˣ) (ε'' : Fin m → ℤˣ) :
    (∏ j : Fin (m + 1), ((l.insertNth (α := fun _ ↦ ℤˣ) u ε'' j : ℤ) : R)) =
      ((u : ℤ) : R) * ∏ j : Fin m, ((ε'' j : ℤ) : R) := by
  rw [Fin.prod_univ_succAbove _ l, Fin.insertNth_apply_same (α := fun _ ↦ ℤˣ)]
  exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by
    rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℤˣ)])
private lemma slotRight_insertNth_succAbove {α : Type*} {m : ℕ} (rest : Fin (m + 1) → α × α)
    (l : Fin (m + 1)) (u : ℤˣ) (ε'' : Fin m → ℤˣ) (s : Fin m) :
    slotRight rest (l.insertNth (α := fun _ ↦ ℤˣ) u ε'') (l.succAbove s) =
      slotRight (rest ∘ l.succAbove) ε'' s := by
  simp [slotRight_def, Fin.insertNth_apply_succAbove (α := fun _ ↦ ℤˣ)]
private lemma slotLeft_insertNth_succAbove {α : Type*} {m : ℕ} (rest : Fin (m + 1) → α × α)
    (l : Fin (m + 1)) (u : ℤˣ) (ε'' : Fin m → ℤˣ) (s : Fin m) :
    slotLeft rest (l.insertNth (α := fun _ ↦ ℤˣ) u ε'') (l.succAbove s) =
      slotLeft (rest ∘ l.succAbove) ε'' s := by
  simp [slotLeft_def, Fin.insertNth_apply_succAbove (α := fun _ ↦ ℤˣ)]
private lemma combSumTilde_cons_eq {α R : Type*} [CommRing R] {m : ℕ} (K : α → α → R)
    (c d : α) (sub : Fin m → α × α) :
    combSumTilde K (Fin.cons (c, d) sub) =
      ∑ ε'' : Fin m → ℤˣ, ∑ τ' : Perm (Fin m), (∏ j : Fin m, ((ε'' j : ℤ) : R)) *
        ∏ i : Fin (m + 1), K (Fin.cases d (fun s ↦ slotRight sub ε'' (τ' s)) i)
          (Fin.cases c (fun s ↦ slotLeft sub ε'' (τ' s)) (i + 1)) := by
  rw [combSumTilde_def, sum_units_filter_zero]; simp_rw [sum_snPrimeFinset_succ]
  refine Finset.sum_congr rfl fun ε'' _ ↦ Finset.sum_congr rfl fun τ' _ ↦ ?_
  rw [prod_mul_sign_perm,
    Fin.prod_univ_succ (f := fun i ↦ ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε'' i : ℤ) : R)),
    Fin.cons_zero, Units.val_one, Int.cast_one, one_mul]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hL : slotRight (Fin.cons (c, d) sub) (Fin.cons 1 ε'')
      (((snPrimeSuccEquivPerm m).symm τ').1 i) =
      Fin.cases d (fun s ↦ slotRight sub ε'' (τ' s)) i := by
    cases i using Fin.cases with
    | zero => simp [snPrimeSuccEquivPerm_symm_zero]
    | succ s => rw [Fin.cases_succ, snPrimeSuccEquivPerm_symm_succ]; simp [slotRight_def]
  have hR : slotLeft (Fin.cons (c, d) sub) (Fin.cons 1 ε'')
      (((snPrimeSuccEquivPerm m).symm τ').1 (i + 1)) =
      Fin.cases c (fun s ↦ slotLeft sub ε'' (τ' s)) (i + 1) := by
    cases i + 1 using Fin.cases with
    | zero => simp [snPrimeSuccEquivPerm_symm_zero]
    | succ s => rw [Fin.cases_succ, snPrimeSuccEquivPerm_symm_succ]; simp [slotLeft_def]
  rw [hL, hR]
private lemma combSumTilde_recurrence_last {α R : Type*} [CommRing R] {m : ℕ} (K : α → α → R)
    (a b : α) (rest : Fin (m + 1) → α × α) :
    combSumTilde K (Fin.cons (a, b) rest) = ∑ l : Fin (m + 1),
      (combSumTilde K (Fin.cons ((rest l).1, b) (rest ∘ l.succAbove)) * K (rest l).2 a -
       combSumTilde K (Fin.cons ((rest l).2, b) (rest ∘ l.succAbove)) * K (rest l).1 a) := by
  rw [combSumTilde_def, sum_units_filter_zero]; simp_rw [sum_snPrimeFinset_succ]
  have hperm (ε' : Fin (m + 1) → ℤˣ) :
      (∑ τ : Perm (Fin (m + 1)), ∏ i : Fin (m + 2),
        ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε' (((snPrimeSuccEquivPerm (m + 1)).symm τ).1 i) : ℤ) : R) *
          K (slotRight (Fin.cons (a, b) rest) (Fin.cons 1 ε')
              (((snPrimeSuccEquivPerm (m + 1)).symm τ).1 i))
            (slotLeft (Fin.cons (a, b) rest) (Fin.cons 1 ε')
              (((snPrimeSuccEquivPerm (m + 1)).symm τ).1 (i + 1)))) =
      ∑ l : Fin (m + 1), ∑ τ' : Perm (Fin m), (∏ j : Fin (m + 1), ((ε' j : ℤ) : R)) *
        (∏ i : Fin (m + 1), K (Fin.cases b (fun s ↦ slotRight rest ε' (l.succAbove (τ' s))) i)
          (Fin.cases (slotLeft rest ε' l)
            (fun s ↦ slotLeft rest ε' (l.succAbove (τ' s))) (i + 1))) *
        K (slotRight rest ε' l) a := by
    rw [← Fintype.sum_equiv (permSplitAtEquiv (Fin.last m)).symm _
      (fun τ ↦ ∏ i : Fin (m + 2), _) (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun τ' _ ↦ ?_
    set τ := (permSplitAtEquiv (Fin.last m)).symm (l, τ')
    set σ := ((snPrimeSuccEquivPerm (m + 1)).symm τ).1
    rw [prod_mul_sign_perm,
      Fin.prod_univ_succ (f := fun i ↦ ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε' i : ℤ) : R)),
      Fin.cons_zero, Units.val_one, Int.cast_one, one_mul]
    conv_lhs => arg 2; rw [Fin.prod_univ_castSucc, fin_last_add_one]
    have hlast : σ (Fin.last (m + 1)) = l.succ := by
      change σ (Fin.last m).succ = l.succ
      simp only [σ, snPrimeSuccEquivPerm_symm_succ, τ, permSplitAtEquiv_symm_apply_at]
    have h0 : σ 0 = 0 := snPrimeSuccEquivPerm_symm_zero τ
    have hi1 (r : Fin m) : σ r.castSucc.succ = (l.succAbove (τ' r)).succ := by
      simp only [σ, snPrimeSuccEquivPerm_symm_succ]
      rw [← Fin.succAbove_last, permSplitAtEquiv_symm_apply_succAbove]
    rw [hlast, h0, slotRight_cons_succ, slotLeft_cons_zero,
      show slotRight rest (Fin.cons 1 ε' ∘ Fin.succ) l = slotRight rest ε' l by
        simp [slotRight_def]]
    simp only [mul_assoc]; congr 2; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hL1 : slotRight (Fin.cons (a, b) rest) (Fin.cons 1 ε') (σ i.castSucc) =
        Fin.cases b (fun s ↦ slotRight rest ε' (l.succAbove (τ' s))) i := by
      cases i using Fin.cases with
      | zero => simp [h0]
      | succ s =>
        change slotRight (Fin.cons (a, b) rest) (Fin.cons 1 ε') (σ s.castSucc.succ) = _
        rw [hi1 s]; simp [slotRight_def]
    have hR1 : slotLeft (Fin.cons (a, b) rest) (Fin.cons 1 ε') (σ (i.castSucc + 1)) =
        Fin.cases (slotLeft rest ε' l) (fun s ↦ slotLeft rest ε' (l.succAbove (τ' s))) (i + 1) := by
      rw [fin_castSucc_add_one]
      rcases eq_or_ne i (Fin.last m) with rfl | him
      · simp [hlast]
      · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq him; rw [Fin.succAbove_last] at hs; subst hs
        rw [hi1 s, fin_castSucc_add_one]; simp [slotLeft_def]
    rw [hL1, hR1]
  simp_rw [hperm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Fintype.sum_equiv (insertSignEquiv l) _ (fun ε' ↦ ∑ τ', _) (fun _ ↦ rfl),
    Fintype.sum_prod_type, sum_unitsInt]; dsimp only [insertSignEquiv, Equiv.coe_fn_mk]
  have hbranch (u : ℤˣ) (c d : α) (hc : c = if u = 1 then (rest l).1 else (rest l).2)
      (hd : d = if u = 1 then (rest l).2 else (rest l).1) :
      (∑ ε'' : Fin m → ℤˣ, ∑ τ' : Perm (Fin m),
        (∏ j : Fin (m + 1), ((l.insertNth (α := fun _ ↦ ℤˣ) u ε'' j : ℤ) : R)) *
          (∏ i : Fin (m + 1),
            K (Fin.cases b (fun s ↦ slotRight rest (l.insertNth u ε'') (l.succAbove (τ' s))) i)
              (Fin.cases (slotLeft rest (l.insertNth u ε'') l)
                (fun s ↦ slotLeft rest (l.insertNth u ε'') (l.succAbove (τ' s))) (i + 1))) *
          K (slotRight rest (l.insertNth u ε'') l) a) =
      ((u : ℤ) : R) * combSumTilde K (Fin.cons (c, b) (rest ∘ l.succAbove)) * K d a := by
    rw [combSumTilde_cons_eq]; simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ε'' _ ↦ Finset.sum_congr rfl fun τ' _ ↦ ?_
    simp_rw [prod_insertNth_sign,
      show slotRight rest (l.insertNth u ε'') l = d by
        rw [slotRight_def, Fin.insertNth_apply_same (α := fun _ ↦ ℤˣ), hd],
      show slotLeft rest (l.insertNth u ε'') l = c by
        rw [slotLeft_def, Fin.insertNth_apply_same (α := fun _ ↦ ℤˣ), hc],
      slotRight_insertNth_succAbove, slotLeft_insertNth_succAbove]; ring
  rw [hbranch 1 (rest l).1 (rest l).2 (by simp) (by simp),
    hbranch (-1) (rest l).2 (rest l).1 (by simp) (by simp)]; simp [sub_eq_add_neg]
private def revSnPerm (m : ℕ) : Perm (Fin (m + 1)) := ((snPrimeSuccEquivPerm m).symm Fin.revPerm).1
private lemma revSnPerm_zero (m : ℕ) : revSnPerm m 0 = 0 :=
  snPrimeSuccEquivPerm_symm_zero Fin.revPerm
private lemma revSnPerm_succ {m : ℕ} (s : Fin m) : revSnPerm m s.succ = s.rev.succ := by
  simp [revSnPerm]
private lemma revSnPerm_mul_self (m : ℕ) : revSnPerm m * revSnPerm m = 1 := by
  ext x; cases x using Fin.cases <;> simp [Perm.mul_apply, revSnPerm_zero, revSnPerm_succ]
private lemma revSnPerm_rev_apply {m : ℕ} (i : Fin (m + 1)) : revSnPerm m i.rev = i + 1 := by
  rcases eq_or_ne i (Fin.last m) with rfl | hi
  · rw [Fin.rev_last, revSnPerm_zero, fin_last_add_one]
  · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hi; rw [Fin.succAbove_last] at hs; subst hs
    rw [show s.castSucc.rev = s.rev.succ from Fin.ext (by simp [Fin.val_rev]; omega),
      revSnPerm_succ, Fin.rev_rev, fin_castSucc_add_one]
private lemma revSnPerm_rev_add_one_apply {m : ℕ} (i : Fin (m + 1)) :
    revSnPerm m (i.rev + 1) = i := by
  cases i using Fin.cases with
  | zero => rw [Fin.rev_zero, fin_last_add_one, revSnPerm_zero]
  | succ s =>
    rw [show s.succ.rev = s.rev.castSucc from Fin.ext (by simp [Fin.val_rev]),
      fin_castSucc_add_one, revSnPerm_succ, Fin.rev_rev]
private lemma combSumTilde_swap {α R : Type*} [CommRing R] {m : ℕ} (K : α → α → R)
    (a b : α) (rest : Fin m → α × α) :
    combSumTilde K (Fin.cons (a, b) rest) =
      combSumTilde (Function.swap K) (Fin.cons (b, a) (Prod.swap ∘ rest)) := by
  rw [combSumTilde_def, combSumTilde_def, sum_units_filter_zero, sum_units_filter_zero]
  refine Finset.sum_congr rfl fun ε' _ ↦ (Finset.sum_bij (fun σ _ ↦ σ * revSnPerm m)
    (fun σ hσ ↦ mem_snPrimeFinset_iff.mpr (by
      rw [Perm.mul_apply, revSnPerm_zero, mem_snPrimeFinset_iff.mp hσ]))
    (fun _ _ _ _ h ↦ mul_right_cancel h)
    (fun σ hσ ↦ ⟨σ * revSnPerm m, mem_snPrimeFinset_iff.mpr (by
        rw [Perm.mul_apply, revSnPerm_zero, mem_snPrimeFinset_iff.mp hσ]),
      by rw [mul_assoc, revSnPerm_mul_self, mul_one]⟩) fun σ _ ↦ ?_).symm
  rw [prod_mul_sign_perm, prod_mul_sign_perm]; congr 1
  conv_rhs => rw [← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Fin.revPerm_apply, Perm.mul_apply, revSnPerm_rev_apply, revSnPerm_rev_add_one_apply,
    Function.swap]
  have hR (z : Fin (m + 1)) : slotRight (Fin.cons (b, a) (Prod.swap ∘ rest)) (Fin.cons 1 ε') z =
      slotLeft (Fin.cons (a, b) rest) (Fin.cons 1 ε') z := by
    cases z using Fin.cases <;> simp [slotRight_def, slotLeft_def]
  have hL (z : Fin (m + 1)) : slotLeft (Fin.cons (b, a) (Prod.swap ∘ rest)) (Fin.cons 1 ε') z =
      slotRight (Fin.cons (a, b) rest) (Fin.cons 1 ε') z := by
    cases z using Fin.cases <;> simp [slotRight_def, slotLeft_def]
  rw [hR, hL]
private lemma combSumTilde_recurrence_first {α R : Type*} [CommRing R] {m : ℕ} (K : α → α → R)
    (a b : α) (rest : Fin (m + 1) → α × α) :
    combSumTilde K (Fin.cons (a, b) rest) = ∑ l : Fin (m + 1),
      (K b (rest l).1 * combSumTilde K (Fin.cons (a, (rest l).2) (rest ∘ l.succAbove)) -
       K b (rest l).2 * combSumTilde K (Fin.cons (a, (rest l).1) (rest ∘ l.succAbove))) := by
  rw [combSumTilde_swap K a b rest, combSumTilde_recurrence_last]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h1 := (combSumTilde_swap K a (rest l).2 (rest ∘ l.succAbove)).symm
  have h2 := (combSumTilde_swap K a (rest l).1 (rest ∘ l.succAbove)).symm
  dsimp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, Function.swap] at h1 h2 ⊢
  change combSumTilde (fun x y ↦ K y x)
      (Fin.cons ((rest l).2, a) (Prod.swap ∘ (rest ∘ l.succAbove))) * K b (rest l).1 -
    combSumTilde (fun x y ↦ K y x)
      (Fin.cons ((rest l).1, a) (Prod.swap ∘ (rest ∘ l.succAbove))) * K b (rest l).2 = _
  rw [h1, h2]; ring

lemma combZ_recurrence {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R) (q : α → α → R)
    {m : ℕ} (x₀ y₀ : α) (rest : Fin (m + 1) → α × α) :
    combZ s t q (Fin.cons (x₀, y₀) rest) = ∑ l : Fin (m + 1),
      (combZTilde s t q (Fin.cons ((rest l).1, y₀) (rest ∘ l.succAbove)) *
          gComb s t q (rest l).2 x₀ +
       combZTilde s t q (Fin.cons (y₀, (rest l).1) (rest ∘ l.succAbove)) *
          gComb s t q x₀ (rest l).2 -
       combZTilde s t q (Fin.cons ((rest l).2, y₀) (rest ∘ l.succAbove)) *
          gComb s t q (rest l).1 x₀ -
       combZTilde s t q (Fin.cons (y₀, (rest l).2) (rest ∘ l.succAbove)) *
          gComb s t q x₀ (rest l).1) := by
  rw [combZ_def, combSum_eq_combSumTilde_sub, combSumTilde_recurrence_last,
    combSumTilde_recurrence_first, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; simp_rw [combZTilde_def]; ring

lemma combW_recurrence {α R : Type*} [CommRing R] {s : α → α → R}
    (hs : ∀ x y, s y x = -s x y) (t : α → R) (q : α → α → R) {m : ℕ} (x₀ y₀ : α)
    (rest : Fin (m + 1) → α × α) :
    combW s t q (Fin.cons (x₀, y₀) rest) = ∑ l : Fin (m + 1),
      (combW s t q (Fin.cons ((rest l).1, y₀) (rest ∘ l.succAbove)) * fComb s t q (rest l).2 x₀ -
       combW s t q (Fin.cons ((rest l).2, y₀) (rest ∘ l.succAbove)) *
         fComb s t q (rest l).1 x₀) := by
  rw [combW_def, combSum_eq_combSumTilde_sub, combSumTilde_recurrence_last,
    combSumTilde_recurrence_first, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [combW_def, combSum_eq_combSumTilde_sub]
  rw [fComb_swap hs t q (rest l).2 x₀, fComb_swap hs t q (rest l).1 x₀]; ring

lemma combW_sub_pow_two_mul_combZ {α R : Type*} [CommRing R] {s : α → α → R}
    (hs : ∀ x y, s y x = -s x y) (t : α → R) {q : α → α → R} {m : ℕ} (x₀ y₀ : α)
    (rest : Fin (m + 1) → α × α) (hx₀ : ElemCompat q x₀ rest)
    (hIH : ∀ p' : Fin (m + 1) → α × α, OffDiagCompat q p' →
      combW s t q p' = 2 ^ (m + 1) * combZ s t q p')
    (hrest : OffDiagCompat q rest) (hy₀ : ElemCompat q y₀ rest) :
    combW s t q (Fin.cons (x₀, y₀) rest) -
        (2 : R) ^ (m + 2) * combZ s t q (Fin.cons (x₀, y₀) rest) =
      (2 : R) ^ (m + 1) * (2 * t x₀ - 1) * combF s t q y₀ rest := by
  rw [combW_recurrence hs, combZ_recurrence, combF_succ, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl12 := elemCompat_of_offDiagCompat_succAbove hrest l
  have hrl := offDiagCompat_comp hrest (Fin.strictMono_succAbove l).injective
  have hy₀l := elemCompat_comp hy₀ l.succAbove
  rw [hIH _ (offDiagCompat_cons hl12.1 hy₀l hrl), hIH _ (offDiagCompat_cons hl12.2 hy₀l hrl),
    combZ_def, combSum_eq_combSumTilde_sub, combZ_def, combSum_eq_combSumTilde_sub,
    ← combZTilde_def, ← combZTilde_def, fComb_eq_sub_gComb hs, fComb_eq_sub_gComb hs]
  have hgx := gComb_add_gComb hs t (compat_symm (hx₀ l).1)
  have hgy := gComb_add_gComb hs t (compat_symm (hx₀ l).2)
  set A₁ := combZTilde s t q (Fin.cons ((rest l).1, y₀) (rest ∘ l.succAbove))
  set B₁ := combZTilde s t q (Fin.cons (y₀, (rest l).1) (rest ∘ l.succAbove))
  set A₂ := combZTilde s t q (Fin.cons ((rest l).2, y₀) (rest ∘ l.succAbove))
  set B₂ := combZTilde s t q (Fin.cons (y₀, (rest l).2) (rest ∘ l.succAbove))
  rw [show (2 : R) ^ (m + 2) = 2 * (2 : R) ^ (m + 1) by ring]
  calc (2 ^ (m + 1) * (A₁ - B₁) * (gComb s t q (rest l).2 x₀ - gComb s t q x₀ (rest l).2) -
        2 ^ (m + 1) * (A₂ - B₂) * (gComb s t q (rest l).1 x₀ - gComb s t q x₀ (rest l).1)) -
      2 * (2 : R) ^ (m + 1) * (A₁ * gComb s t q (rest l).2 x₀ + B₁ * gComb s t q x₀ (rest l).2 -
        A₂ * gComb s t q (rest l).1 x₀ - B₂ * gComb s t q x₀ (rest l).1)
      = 2 ^ (m + 1) * ((A₂ + B₂) * (gComb s t q (rest l).1 x₀ + gComb s t q x₀ (rest l).1) -
          (A₁ + B₁) * (gComb s t q (rest l).2 x₀ + gComb s t q x₀ (rest l).2)) := by ring
    _ = 2 ^ (m + 1) * (2 * t x₀ - 1) *
          ((A₁ + B₁) * (2 * t (rest l).2 - 1) - (A₂ + B₂) * (2 * t (rest l).1 - 1)) := by
        rw [hgx, hgy]; ring
private lemma prod_add_negOnePow_prod_eq_sum {R : Type*} [CommRing R] :
    ∀ {n : ℕ} (A B U : Fin (n + 1) → R), (∀ i, A i + B i = -U i) →
      (∏ i : Fin (n + 1), A i) + (-1 : R) ^ n * (∏ i : Fin (n + 1), B i) =
        ∑ j : Fin (n + 1), (-1 : R) ^ (j.1 + 1) *
          ∏ i : Fin (n + 1), if i < j then B i else if i = j then U i else A i
  | 0, A, B, U, h => by simp [h 0]
  | n + 1, A, B, U, h => by
    have ih := prod_add_negOnePow_prod_eq_sum (fun i : Fin (n + 1) ↦ A i.succ)
      (fun i : Fin (n + 1) ↦ B i.succ) (fun i : Fin (n + 1) ↦ U i.succ) (fun i ↦ h i.succ)
    rw [Fin.prod_univ_succ (f := A), Fin.prod_univ_succ (f := B), Fin.sum_univ_succ]
    calc A 0 * (∏ i : Fin (n + 1), A i.succ) +
          (-1 : R) ^ (n + 1) * (B 0 * ∏ i : Fin (n + 1), B i.succ)
        = (-U 0) * (∏ i : Fin (n + 1), A i.succ) -
            B 0 * ((∏ i : Fin (n + 1), A i.succ) + (-1 : R) ^ n * ∏ i : Fin (n + 1), B i.succ) := by
          rw [eq_sub_of_add_eq (h 0), show (-1 : R) ^ (n + 1) = -(-1 : R) ^ n by ring]; ring
      _ = (-U 0) * (∏ i : Fin (n + 1), A i.succ) -
            B 0 * ∑ j : Fin (n + 1), (-1 : R) ^ (j.1 + 1) * ∏ i : Fin (n + 1),
              if i < j then B i.succ else if i = j then U i.succ else A i.succ := by rw [ih]
      _ = (-1 : R) ^ (0 + 1) *
            (∏ i : Fin (n + 2), if i < 0 then B i else if i = 0 then U i else A i) +
            ∑ j : Fin (n + 1), (-1 : R) ^ (j.succ.1 + 1) * ∏ i : Fin (n + 2),
              if i < j.succ then B i else if i = j.succ then U i else A i := by
          rw [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]; congr 1
          · conv_rhs => rw [Fin.prod_univ_succ]
            simp [Fin.succ_ne_zero]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_; conv_rhs => rw [Fin.prod_univ_succ]
            simp only [Fin.succ_pos, ↓reduceIte, Fin.succ_lt_succ_iff, Fin.succ_inj,
              Fin.val_succ, pow_succ']; ring
private lemma combZTilde_swap_rev {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R)
    (q : α → α → R) {m : ℕ} (x₀ y₀ : α) (rest : Fin m → α × α) :
    combZTilde s t q (Fin.cons (y₀, x₀) rest) =
      ∑ ε ∈ (Finset.univ : Finset (Fin (m + 1) → ℤˣ)).filter (fun ε ↦ ε 0 = 1),
        ∑ σ ∈ snPrimeFinset (m + 1), (∏ i : Fin (m + 1), ((ε (σ i) : ℤ) : R)) *
          ((-1 : R) ^ m * ∏ i : Fin (m + 1),
            gComb s t q (slotLeft (Fin.cons (x₀, y₀) rest) ε (σ (i + 1)))
              (slotRight (Fin.cons (x₀, y₀) rest) ε (σ i))) := by
  rw [combZTilde_def, combSumTilde_swap, combSumTilde_def, sum_units_filter_zero,
    sum_units_filter_zero, ← Fintype.sum_equiv (Equiv.neg (Fin m → ℤˣ)) _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun ε' _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Equiv.neg_apply, Function.swap]
  rw [prod_mul_sign_perm,
    Fin.prod_univ_succ (f := fun i ↦ ((Fin.cons (α := fun _ ↦ ℤˣ) 1 (-ε') i : ℤ) : R)),
    Equiv.prod_comp σ (fun i ↦ ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε' i : ℤ) : R)),
    Fin.prod_univ_succ (f := fun i ↦ ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε' i : ℤ) : R))]
  simp only [Fin.cons_zero, Fin.cons_succ, Pi.neg_apply, unitsInt_cast_neg, Finset.prod_neg,
    Finset.card_univ, Fintype.card_fin, Units.val_one, Int.cast_one, one_mul]
  have hL (z : Fin (m + 1)) : slotLeft (Fin.cons (x₀, y₀) (Prod.swap ∘ rest)) (Fin.cons 1 (-ε')) z =
      slotLeft (Fin.cons (x₀, y₀) rest) (Fin.cons 1 ε') z := by
    cases z using Fin.cases with
    | zero => simp [slotLeft_def]
    | succ c => rcases Int.units_eq_one_or (ε' c) with h | h <;> simp [slotLeft_def, h]
  have hR (z : Fin (m + 1)) :
      slotRight (Fin.cons (x₀, y₀) (Prod.swap ∘ rest)) (Fin.cons 1 (-ε')) z =
        slotRight (Fin.cons (x₀, y₀) rest) (Fin.cons 1 ε') z := by
    cases z using Fin.cases with
    | zero => simp [slotRight_def]
    | succ c => rcases Int.units_eq_one_or (ε' c) with h | h <;> simp [slotRight_def, h]
  simp_rw [hL, hR]; ring
private lemma combZTilde_add_swap {α R : Type*} [CommRing R] {s : α → α → R}
    (hs : ∀ x y, s y x = -s x y) (t : α → R) {q : α → α → R} {m : ℕ} (x₀ y₀ : α)
    (rest : Fin m → α × α) (hp : OffDiagCompat q (Fin.cons (x₀, y₀) rest))
    (hxy : m = 0 → Compat q x₀ y₀) :
    combZTilde s t q (Fin.cons (x₀, y₀) rest) + combZTilde s t q (Fin.cons (y₀, x₀) rest) =
      ∑ j : Fin (m + 1), combZSplit s t q j (Fin.cons (α := fun _ ↦ α × α) (x₀, y₀) rest) := by
  set p : Fin (m + 1) → α × α := Fin.cons (x₀, y₀) rest
  rw [combZTilde_swap_rev s t q x₀ y₀ rest, combZTilde_def, combSumTilde_def,
    ← Finset.sum_add_distrib]
  simp_rw [combZSplit, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε hε ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.sum_comm]; refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [Finset.prod_mul_distrib, ← mul_add, prod_add_negOnePow_prod_eq_sum _ _
    (fun i ↦ (2 * t (slotRight p ε (σ i)) - 1) * (2 * t (slotLeft p ε (σ (i + 1))) - 1))]
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · intro i; refine gComb_add_gComb hs t ?_
    rcases eq_or_ne m 0 with rfl | hm
    · rw [show i = 0 from Fin.ext (by omega), show (0 : Fin (0 + 1)) + 1 = 0 from rfl,
        mem_snPrimeFinset_iff.mp hσ]
      simp only [p, slotRight_cons_zero, slotLeft_cons_zero, (Finset.mem_filter.mp hε).2,
        ↓reduceIte]
      exact compat_symm (hxy rfl)
    · have hne : σ i ≠ σ (i + 1) := fun h ↦ by
        have h' := congrArg Fin.val (σ.injective h)
        simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 1)] at h'
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.2) with hlast | hlt
        · rw [show i.1 + 1 = m + 1 from hlast, Nat.mod_self] at h'; omega
        · rw [Nat.mod_eq_of_lt hlt] at h'; omega
      refine hp (σ i) (σ (i + 1)) hne _ ?_ _ ?_
      · simp only [slotRight_def]; split_ifs <;> simp
      · simp only [slotLeft_def]; split_ifs <;> simp
private def subIdx {m d : ℕ} (S : Finset (Fin m)) (hS : S.card = d) : Fin d → Fin m :=
  fun r ↦ (S.orderIsoOfFin hS r).1
private lemma strictMono_subIdx {m d : ℕ} (S : Finset (Fin m)) (hS : S.card = d) :
    StrictMono (subIdx S hS) := fun _ _ h ↦ (S.orderIsoOfFin hS).strictMono h
private lemma range_subIdx {m d : ℕ} (S : Finset (Fin m)) (hS : S.card = d) :
    Set.range (subIdx S hS) = (S : Set (Fin m)) := by
  ext x; simp only [Set.mem_range, subIdx, Finset.mem_coe]
  exact ⟨by rintro ⟨r, rfl⟩; exact (S.orderIsoOfFin hS r).2, fun hx ↦
    ⟨(S.orderIsoOfFin hS).symm ⟨x, hx⟩,
      congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply _)⟩⟩
private lemma permSplitSubsetEquiv_symm_lt {m d : ℕ} (hd : d ≤ m)
    (S : {S : Finset (Fin m) // S.card = d}) (μ : Perm (Fin d)) (η : Perm (Fin (m - d)))
    (r : Fin d) :
    (permSplitSubsetEquiv m d hd).symm (S, μ, η) ⟨r.1, lt_of_lt_of_le r.2 hd⟩ =
      subIdx S.1 S.2 (μ r) := by simp [permSplitSubsetEquiv, splitSubsetInv, subIdx, r.2]
private lemma permSplitSubsetEquiv_symm_ge {m d : ℕ} (hd : d ≤ m)
    (S : {S : Finset (Fin m) // S.card = d}) (μ : Perm (Fin d)) (η : Perm (Fin (m - d)))
    (r : Fin (m - d)) : (permSplitSubsetEquiv m d hd).symm (S, μ, η) ⟨d + r.1, by omega⟩ =
      subIdx S.1ᶜ (compl_card_of_eq S.2) (η r) := by
  simp [permSplitSubsetEquiv, splitSubsetInv, subIdx, show ¬ (d + r.1 < d) by omega]
private def splitSignSubsetEquiv {m d : ℕ} (S : Finset (Fin m)) (hS : S.card = d) :
    (Fin m → ℤˣ) ≃ (Fin d → ℤˣ) × (Fin (m - d) → ℤˣ) where
  toFun ε' := (ε' ∘ subIdx S hS, ε' ∘ subIdx Sᶜ (compl_card_of_eq hS))
  invFun p x :=
    if hx : x ∈ S then p.1 ((S.orderIsoOfFin hS).symm ⟨x, hx⟩)
    else p.2 ((Sᶜ.orderIsoOfFin (compl_card_of_eq hS)).symm ⟨x, Finset.mem_compl.mpr hx⟩)
  left_inv ε' := funext fun x ↦ by dsimp only; split_ifs with hx <;> simp [subIdx]
  right_inv p := by
    refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_) <;> dsimp only [Function.comp_apply]
    · split_ifs with hx
      · exact congrArg p.1 ((S.orderIsoOfFin hS).symm_apply_apply r)
      · exact absurd (S.orderIsoOfFin hS r).2 hx
    · split_ifs with hx
      · exact absurd hx (Finset.mem_compl.mp (Sᶜ.orderIsoOfFin (compl_card_of_eq hS) r).2)
      · exact congrArg p.2 ((Sᶜ.orderIsoOfFin (compl_card_of_eq hS)).symm_apply_apply r)
private lemma prod_fin_split_at {M : Type*} [CommMonoid M] {m : ℕ} (j : Fin (m + 1))
    (P : Fin (m + 1) → M) :
    (∏ i : Fin (m + 1), P i) = (∏ r : Fin j.1, P ⟨r.1, lt_trans r.2 j.2⟩) * P j *
      ∏ s : Fin (m - j.1), P ⟨j.1 + 1 + s.1, by omega⟩ := by
  let f₁ : Fin j.1 → Fin (m + 1) := fun r ↦ ⟨r.1, lt_trans r.2 j.2⟩
  let f₂ : Fin (m - j.1) → Fin (m + 1) := fun s ↦ ⟨j.1 + 1 + s.1, by omega⟩
  let S₁ := Finset.univ.image f₁; let S₂ := Finset.univ.image f₂
  have hd1 : Disjoint S₁ {j} := Finset.disjoint_singleton_right.mpr fun h ↦
    let ⟨r, _, hr⟩ := Finset.mem_image.mp h; r.2.ne (congrArg Fin.val hr)
  have hd2 : Disjoint (S₁ ∪ {j}) S₂ := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx2
    rcases Finset.mem_union.mp hx1 with hx1 | hx1
    · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hx1
      have hv := congrArg Fin.val hr; dsimp [f₁, f₂] at hv; omega
    · have hv := congrArg Fin.val (Finset.mem_singleton.mp hx1); dsimp [f₂] at hv; omega
  have huniv : (Finset.univ : Finset (Fin (m + 1))) = (S₁ ∪ {j}) ∪ S₂ := by
    ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, true_iff, S₁, S₂,
      Finset.mem_image, true_and]
    rcases lt_trichotomy x.1 j.1 with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨⟨x.1, hlt⟩, Fin.ext rfl⟩)
    · exact Or.inl (Or.inr (Fin.ext heq))
    · exact Or.inr ⟨⟨x.1 - (j.1 + 1), by omega⟩, Fin.ext (by dsimp [f₂]; omega)⟩
  rw [huniv, Finset.prod_union hd2, Finset.prod_union hd1, Finset.prod_singleton,
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp [f₁] at hv; exact hv)),
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp [f₂] at hv; omega))]
private lemma combZSplit_cons_eq {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R)
    (q : α → α → R) {m : ℕ} (j : Fin (m + 1)) (x₀ y₀ : α) (sub₀ : Fin m → α × α) :
    combZSplit s t q j (Fin.cons (α := fun _ ↦ α × α) (x₀, y₀) sub₀) =
      (-1 : R) ^ (j.1 + 1) * ∑ S : {S : Finset (Fin m) // S.card = j.1},
        combH s t q y₀ (sub₀ ∘ subIdx S.1 S.2) *
          combGCal s t q (sub₀ ∘ subIdx S.1ᶜ (compl_card_of_eq S.2)) x₀ := by
  have hj : j.1 ≤ m := Nat.le_of_lt_succ j.2
  rw [combZSplit, sum_units_filter_zero]; congr 1; simp_rw [sum_snPrimeFinset_succ]
  rw [Finset.sum_comm, ← Fintype.sum_equiv (permSplitSubsetEquiv m j.1 hj).symm _ _ (fun _ ↦ rfl)]
  simp_rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  conv_rhs => rw [combH, Finset.sum_comm, combGCal]; arg 2; rw [Finset.sum_comm]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [← Fintype.sum_equiv (splitSignSubsetEquiv S.1 S.2).symm _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun ε₁ _ ↦ Finset.sum_congr rfl fun ε₂ _ ↦ ?_
  set ε' := (splitSignSubsetEquiv S.1 S.2).symm (ε₁, ε₂)
  set τ := (permSplitSubsetEquiv m j.1 hj).symm (S, μ, η)
  set σ := ((snPrimeSuccEquivPerm m).symm τ).1
  set p : Fin (m + 1) → α × α := Fin.cons (x₀, y₀) sub₀
  set ε : Fin (m + 1) → ℤˣ := Fin.cons 1 ε'
  have hεS (r : Fin j.1) : ε' (subIdx S.1 S.2 r) = ε₁ r :=
    congrFun (congrArg Prod.fst ((splitSignSubsetEquiv S.1 S.2).apply_symm_apply (ε₁, ε₂))) r
  have hεSc (r : Fin (m - j.1)) : ε' (subIdx S.1ᶜ (compl_card_of_eq S.2) r) = ε₂ r :=
    congrFun (congrArg Prod.snd ((splitSignSubsetEquiv S.1 S.2).apply_symm_apply (ε₁, ε₂))) r
  have hτ1 (r : Fin j.1) : τ ⟨r.1, lt_of_lt_of_le r.2 hj⟩ = subIdx S.1 S.2 (μ r) :=
    permSplitSubsetEquiv_symm_lt hj S μ η r
  have hτ2 (r : Fin (m - j.1)) : τ ⟨j.1 + r.1, by omega⟩ =
      subIdx S.1ᶜ (compl_card_of_eq S.2) (η r) := permSplitSubsetEquiv_symm_ge hj S μ η r
  have hsign : (∏ i : Fin (m + 1), ((ε (σ i) : ℤ) : R)) =
      (∏ r : Fin j.1, ((ε₁ r : ℤ) : R)) * ∏ r : Fin (m - j.1), ((ε₂ r : ℤ) : R) := by
    rw [Equiv.prod_comp σ (fun i ↦ ((ε i : ℤ) : R)), Fin.prod_univ_succ,
      show ε 0 = 1 from rfl, Units.val_one, Int.cast_one, one_mul]
    simp only [ε, Fin.cons_succ]
    rw [← Finset.prod_compl_mul_prod S.1, mul_comm, ← Finset.prod_coe_sort S.1,
      ← Finset.prod_coe_sort S.1ᶜ, ← Equiv.prod_comp (S.1.orderIsoOfFin S.2).toEquiv,
      ← Equiv.prod_comp (S.1ᶜ.orderIsoOfFin (compl_card_of_eq S.2)).toEquiv]
    exact congrArg₂ _
      (Finset.prod_congr rfl fun r _ ↦ congrArg Int.cast (congrArg Units.val (hεS r)))
      (Finset.prod_congr rfl fun r _ ↦ congrArg Int.cast (congrArg Units.val (hεSc r)))
  have hσ0 : σ 0 = 0 := snPrimeSuccEquivPerm_symm_zero τ
  have hR_lt (c : ℕ) (hc : c < j.1) : slotRight p ε (σ ⟨c + 1, by omega⟩) =
      slotRight (sub₀ ∘ subIdx S.1 S.2) ε₁ (μ ⟨c, hc⟩) := by
    rw [show (⟨c + 1, by omega⟩ : Fin (m + 1)) = (⟨c, lt_of_lt_of_le hc hj⟩ : Fin m).succ from rfl,
      snPrimeSuccEquivPerm_symm_succ, hτ1 ⟨c, hc⟩]; simp [p, ε, slotRight_def, hεS]
  have hL_lt (r : Fin j.1) : slotLeft p ε (σ (⟨r.1, lt_trans r.2 j.2⟩ + 1)) =
      slotLeft (sub₀ ∘ subIdx S.1 S.2) ε₁ (μ r) := by
    have hlt : r.1 + 1 < m + 1 := Nat.succ_lt_succ (lt_of_lt_of_le r.2 hj)
    rw [show (⟨r.1, lt_trans r.2 j.2⟩ + 1 : Fin (m + 1)) =
        (⟨r.1, lt_of_lt_of_le r.2 hj⟩ : Fin m).succ from
          Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hlt]),
      snPrimeSuccEquivPerm_symm_succ, hτ1 r]; simp [p, ε, slotLeft_def, hεS]
  have hR_ge (r : Fin (m - j.1)) : slotRight p ε (σ ⟨j.1 + 1 + r.1, by omega⟩) =
      slotRight (sub₀ ∘ subIdx S.1ᶜ (compl_card_of_eq S.2)) ε₂ (η r) := by
    rw [show (⟨j.1 + 1 + r.1, by omega⟩ : Fin (m + 1)) = (⟨j.1 + r.1, by omega⟩ : Fin m).succ from
      Fin.ext (by dsimp; omega), snPrimeSuccEquivPerm_symm_succ, hτ2 r]
    simp [p, ε, slotRight_def, hεSc]
  have hL_ge (c : ℕ) (hc : c < m - j.1) : slotLeft p ε (σ ⟨j.1 + c + 1, by omega⟩) =
      slotLeft (sub₀ ∘ subIdx S.1ᶜ (compl_card_of_eq S.2)) ε₂ (η ⟨c, hc⟩) := by
    rw [show (⟨j.1 + c + 1, by omega⟩ : Fin (m + 1)) = (⟨j.1 + c, by omega⟩ : Fin m).succ from rfl,
      snPrimeSuccEquivPerm_symm_succ, hτ2 ⟨c, hc⟩]; simp [p, ε, slotLeft_def, hεSc]
  set term : Fin (m + 1) → R := fun i ↦
    if i < j then gComb s t q (slotLeft p ε (σ (i + 1))) (slotRight p ε (σ i))
    else if i = j then (2 * t (slotRight p ε (σ i)) - 1) * (2 * t (slotLeft p ε (σ (i + 1))) - 1)
    else gComb s t q (slotRight p ε (σ i)) (slotLeft p ε (σ (i + 1)))
  rw [hsign, prod_fin_split_at j term]
  have hp1 : (∏ r : Fin j.1, term ⟨r.1, lt_trans r.2 j.2⟩) = ∏ r : Fin j.1,
      gComb s t q (slotLeft (sub₀ ∘ subIdx S.1 S.2) ε₁ (μ r))
        (Fin.cases y₀ (fun z ↦ slotRight (sub₀ ∘ subIdx S.1 S.2) ε₁ (μ z)) r.castSucc) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_; dsimp only [term]
    rw [ite_eq_left (show (⟨r.1, lt_trans r.2 j.2⟩ : Fin (m + 1)) < j from r.2), hL_lt r]; congr 1
    rcases r with ⟨_ | c, hr⟩
    · rw [show (⟨0, lt_trans hr j.2⟩ : Fin (m + 1)) = 0 from rfl, hσ0]; simp [p, ε, slotRight_def]
    · rw [hR_lt c (by omega)]; rfl
  have hpj : term j =
      (2 * t (Fin.cases y₀ (fun z ↦ slotRight (sub₀ ∘ subIdx S.1 S.2) ε₁ (μ z)) (Fin.last j.1))
          - 1) *
        (2 * t (if h0 : 0 < m - j.1 then
            slotLeft (sub₀ ∘ subIdx S.1ᶜ (compl_card_of_eq S.2)) ε₂ (η ⟨0, h0⟩) else x₀) - 1) := by
    dsimp only [term]; rw [ite_eq_right (lt_irrefl j), ite_eq_left rfl]
    congr 1 <;> congr 1 <;> congr 1 <;> congr 1
    · rcases j with ⟨_ | c, hj'⟩
      · rw [show σ ⟨0, hj'⟩ = 0 from hσ0]; simp [p, ε, slotRight_def]
      · rw [hR_lt c (Nat.lt_succ_self c)]; rfl
    · split_ifs with h0
      · have hlt : j.1 + 1 < m + 1 := by omega
        rw [show j + 1 = ⟨j.1 + 0 + 1, by omega⟩ from
          Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hlt]), hL_ge 0 h0]
      · rw [show j = Fin.last m from Fin.ext (by dsimp; omega), fin_last_add_one, hσ0]
        simp [p, ε, slotLeft_def]
  have hp2 : (∏ r : Fin (m - j.1), term ⟨j.1 + 1 + r.1, by omega⟩) = ∏ r : Fin (m - j.1),
      gComb s t q (slotRight (sub₀ ∘ subIdx S.1ᶜ (compl_card_of_eq S.2)) ε₂ (η r))
        (if hr : r.1 + 1 < m - j.1 then
          slotLeft (sub₀ ∘ subIdx S.1ᶜ (compl_card_of_eq S.2)) ε₂ (η ⟨r.1 + 1, hr⟩) else x₀) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_; dsimp only [term]
    rw [ite_eq_right (by simp [Fin.lt_def]; omega),
      ite_eq_right (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega), hR_ge r]
    congr 1; split_ifs with hr
    · have hlt : j.1 + 1 + r.1 + 1 < m + 1 := by omega
      rw [show (⟨j.1 + 1 + r.1, by omega⟩ + 1 : Fin (m + 1)) = ⟨j.1 + (r.1 + 1) + 1, by omega⟩ from
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hlt]; omega), hL_ge (r.1 + 1) hr]
    · rw [show (⟨j.1 + 1 + r.1, by omega⟩ : Fin (m + 1)) = Fin.last m from
        Fin.ext (by dsimp; omega), fin_last_add_one, hσ0]; simp [p, ε, slotLeft_def]
  rw [hp1, hpj, hp2]; ring
private lemma combG_cons_eq {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R)
    (q : α → α → R) {d : ℕ} (x₀ y₀ : α) (sub : Fin d → α × α) :
    combG s t q (Fin.cons (α := fun _ ↦ α × α) (x₀, y₀) sub) =
      combGCal s t q sub x₀ * (2 * t y₀ - 1) - combGCal s t q sub y₀ * (2 * t x₀ - 1) := by
  have hhalf (a b : α) :
      (∑ ε' : Fin d → ℤˣ, ∑ σ ∈ snPrimeFinset (d + 1),
        (∏ i : Fin (d + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε' (σ i) : ℤ) : R)) *
          (2 * t (slotLeft (Fin.cons (a, b) sub) (Fin.cons 1 ε') (σ (1 : Fin (d + 1)))) - 1) *
          (∏ i : Fin ((d + 1) - 1), gComb s t q
            (slotRight (Fin.cons (a, b) sub) (Fin.cons 1 ε') (σ ⟨i.1 + 1, by omega⟩))
            (slotLeft (Fin.cons (a, b) sub) (Fin.cons 1 ε') (σ (⟨i.1 + 1, by omega⟩ + 1)))) *
          (2 * t (slotRight (Fin.cons (a, b) sub) (Fin.cons 1 ε') (σ 0)) - 1)) =
      combGCal s t q sub a * (2 * t b - 1) := by
    rw [combGCal, Finset.sum_mul]; simp_rw [sum_snPrimeFinset_succ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ε' _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
    set σ := ((snPrimeSuccEquivPerm d).symm η).1
    have hσ0 : σ 0 = 0 := snPrimeSuccEquivPerm_symm_zero η
    have hsign : (∏ i : Fin (d + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε' (σ i) : ℤ) : R)) =
        ∏ r : Fin d, ((ε' r : ℤ) : R) := by
      rw [Equiv.prod_comp σ (fun i ↦ ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε' i : ℤ) : R)),
        Fin.prod_univ_succ]; simp
    have hfirst : slotLeft (Fin.cons (a, b) sub) (Fin.cons 1 ε') (σ (1 : Fin (d + 1))) =
        if h0 : 0 < d then slotLeft sub ε' (η ⟨0, h0⟩) else a := by
      split_ifs with h0
      · rw [show (1 : Fin (d + 1)) = (⟨0, h0⟩ : Fin d).succ from
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < d + 1)]),
          snPrimeSuccEquivPerm_symm_succ]; simp [slotLeft_def]
      · have hd0 : d = 0 := by omega
        subst hd0; rw [show (1 : Fin 1) = 0 from rfl, hσ0]; simp [slotLeft_def]
    have hmid : (∏ i : Fin d,
        gComb s t q (slotRight (Fin.cons (a, b) sub) (Fin.cons 1 ε') (σ i.succ))
          (slotLeft (Fin.cons (a, b) sub) (Fin.cons 1 ε') (σ (i.succ + 1)))) =
        ∏ i : Fin d, gComb s t q (slotRight sub ε' (η i))
          (if hi : i.1 + 1 < d then slotLeft sub ε' (η ⟨i.1 + 1, hi⟩) else a) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [snPrimeSuccEquivPerm_symm_succ, show slotRight (Fin.cons (a, b) sub) (Fin.cons 1 ε')
        (η i).succ = slotRight sub ε' (η i) by simp [slotRight_def]]
      congr 1; split_ifs with hi
      · rw [show (i.succ + 1 : Fin (d + 1)) = (⟨i.1 + 1, hi⟩ : Fin d).succ from
          Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : i.1 + 1 + 1 < d + 1)]),
          snPrimeSuccEquivPerm_symm_succ]; simp [slotLeft_def]
      · rw [show i.succ = Fin.last d from Fin.ext (by dsimp; omega), fin_last_add_one, hσ0]
        simp [slotLeft_def]
    rw [hsign, hfirst, show slotRight (Fin.cons (a, b) sub) (Fin.cons 1 ε') (σ 0) = b by
      rw [hσ0]; simp [slotRight_def]]
    exact congrArg (· * (2 * t b - 1)) (congrArg (_ * ·) hmid)
  rw [combG, sum_units_cons, ← hhalf x₀ y₀, ← hhalf y₀ x₀, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun ε' _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hR (z : Fin (d + 1)) : slotRight (Fin.cons (x₀, y₀) sub) (Fin.cons (-1) ε') z =
      slotRight (Fin.cons (y₀, x₀) sub) (Fin.cons 1 ε') z := by
    cases z using Fin.cases <;> simp [slotRight_def]
  have hL (z : Fin (d + 1)) : slotLeft (Fin.cons (x₀, y₀) sub) (Fin.cons (-1) ε') z =
      slotLeft (Fin.cons (y₀, x₀) sub) (Fin.cons 1 ε') z := by
    cases z using Fin.cases <;> simp [slotLeft_def]
  have hsign : (∏ i : Fin (d + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) (-1) ε' (σ i) : ℤ) : R)) =
      -(∏ i : Fin (d + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε' (σ i) : ℤ) : R)) := by
    rw [Equiv.prod_comp σ (fun i ↦ ((Fin.cons (α := fun _ ↦ ℤˣ) (-1) ε' i : ℤ) : R)),
      Equiv.prod_comp σ (fun i ↦ ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε' i : ℤ) : R)),
      Fin.prod_univ_succ, Fin.prod_univ_succ]; simp
  simp_rw [hR, hL, hsign]; ring
private lemma combGCal_zero_eq {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R)
    (q : α → α → R) (sub : Fin 0 → α × α) (x : α) : combGCal s t q sub x = 2 * t x - 1 := by
  rw [combGCal, Fintype.sum_unique, Fintype.sum_unique]; simp
private lemma combGCal_succ_eq {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R)
    (q : α → α → R) {d : ℕ} (sub' : Fin (d + 1) → α × α) (x : α) :
    combGCal s t q sub' x = ∑ h : Fin (d + 1),
      ((2 * t (sub' h).1 - 1) * combZTilde s t q (Fin.cons (x, (sub' h).2) (sub' ∘ h.succAbove)) -
       (2 * t (sub' h).2 - 1) *
         combZTilde s t q (Fin.cons (x, (sub' h).1) (sub' ∘ h.succAbove))) := by
  rw [combGCal]
  have hperm (ε : Fin (d + 1) → ℤˣ) :
      (∑ η : Perm (Fin (d + 1)), (∏ r : Fin (d + 1), ((ε r : ℤ) : R)) *
        (2 * t (if h0 : (0 : ℕ) < d + 1 then slotLeft sub' ε (η ⟨0, h0⟩) else x) - 1) *
        ∏ i : Fin (d + 1), gComb s t q (slotRight sub' ε (η i))
          (if hi : i.1 + 1 < d + 1 then slotLeft sub' ε (η ⟨i.1 + 1, hi⟩) else x)) =
      ∑ h : Fin (d + 1), ∑ η' : Perm (Fin d),
        (∏ r : Fin (d + 1), ((ε r : ℤ) : R)) * (2 * t (slotLeft sub' ε h) - 1) *
          ∏ i : Fin (d + 1), gComb s t q (Fin.cases (slotRight sub' ε h)
              (fun z ↦ slotRight sub' ε (h.succAbove (η' z))) i)
            (Fin.cases x (fun z ↦ slotLeft sub' ε (h.succAbove (η' z))) (i + 1)) := by
    rw [← Fintype.sum_equiv (permSplitAtEquiv (0 : Fin (d + 1))).symm _
      (fun η ↦ _ * ∏ i : Fin (d + 1), _) (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun η' _ ↦ ?_
    set η := (permSplitAtEquiv (0 : Fin (d + 1))).symm (h, η')
    have hη0 : η 0 = h := permSplitAtEquiv_symm_apply_at 0 h η'
    have hηs (z : Fin d) : η z.succ = h.succAbove (η' z) := by
      rw [← Fin.succAbove_zero, permSplitAtEquiv_symm_apply_succAbove]
    rw [dite_eq_left (Nat.zero_lt_succ d),
      show (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = 0 from rfl, hη0]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 : slotRight sub' ε (η i) =
        Fin.cases (slotRight sub' ε h) (fun z ↦ slotRight sub' ε (h.succAbove (η' z))) i := by
      cases i using Fin.cases with | zero => rw [hη0]; rfl | succ z => rw [hηs z, Fin.cases_succ]
    have h2 : (if hi : i.1 + 1 < d + 1 then slotLeft sub' ε (η ⟨i.1 + 1, hi⟩) else x) =
        Fin.cases x (fun z ↦ slotLeft sub' ε (h.succAbove (η' z))) (i + 1) := by
      split_ifs with hi
      · let z : Fin d := ⟨i.1, by omega⟩
        rw [show (⟨i.1 + 1, hi⟩ : Fin (d + 1)) = z.succ from rfl, hηs z,
          show i + 1 = z.succ from Fin.ext (by simp [z, Fin.val_add, Nat.mod_eq_of_lt hi]),
          Fin.cases_succ]
      · rw [show i = Fin.last d from Fin.ext (by dsimp; omega), fin_last_add_one]; rfl
    rw [h1, h2]
  simp_rw [hperm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Fintype.sum_equiv (insertSignEquiv h) _ (fun ε ↦ ∑ η', _) (fun _ ↦ rfl),
    Fintype.sum_prod_type, sum_unitsInt]; dsimp only [insertSignEquiv, Equiv.coe_fn_mk]
  have hbranch (u : ℤˣ) (a b : α) (ha : a = if u = 1 then (sub' h).1 else (sub' h).2)
      (hb : b = if u = 1 then (sub' h).2 else (sub' h).1) :
      (∑ ε'' : Fin d → ℤˣ, ∑ η' : Perm (Fin d),
        (∏ r : Fin (d + 1), ((h.insertNth (α := fun _ ↦ ℤˣ) u ε'' r : ℤ) : R)) *
          (2 * t (slotLeft sub' (h.insertNth u ε'') h) - 1) *
          ∏ i : Fin (d + 1), gComb s t q (Fin.cases (slotRight sub' (h.insertNth u ε'') h)
              (fun z ↦ slotRight sub' (h.insertNth u ε'') (h.succAbove (η' z))) i)
            (Fin.cases x
              (fun z ↦ slotLeft sub' (h.insertNth u ε'') (h.succAbove (η' z))) (i + 1))) =
      ((u : ℤ) : R) * ((2 * t a - 1) *
        combZTilde s t q (Fin.cons (x, b) (sub' ∘ h.succAbove))) := by
    rw [combZTilde_def, combSumTilde_cons_eq]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε'' _ ↦ Finset.sum_congr rfl fun η' _ ↦ ?_
    simp_rw [prod_insertNth_sign,
      show slotLeft sub' (h.insertNth u ε'') h = a by
        rw [slotLeft_def, Fin.insertNth_apply_same (α := fun _ ↦ ℤˣ), ha],
      show slotRight sub' (h.insertNth u ε'') h = b by
        rw [slotRight_def, Fin.insertNth_apply_same (α := fun _ ↦ ℤˣ), hb],
      slotRight_insertNth_succAbove, slotLeft_insertNth_succAbove]; ring
  rw [hbranch 1 (sub' h).1 (sub' h).2 (by simp) (by simp),
    hbranch (-1) (sub' h).2 (sub' h).1 (by simp) (by simp)]; simp [sub_eq_add_neg]
private def rem2 {d : ℕ} (u h : Fin (d + 2)) : Fin d → Fin (d + 2) :=
  if huh : h ≠ u then u.succAbove ∘ (Classical.choose (Fin.exists_succAbove_eq huh)).succAbove
  else fun i ↦ ⟨i.1, by omega⟩
private lemma rem2_succAbove_right {d : ℕ} (u : Fin (d + 2)) (h' : Fin (d + 1)) :
    rem2 u (u.succAbove h') = u.succAbove ∘ h'.succAbove := by
  rw [rem2]; split_ifs with huh
  · rw [Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq huh))]
  · exact absurd (Fin.succAbove_ne u h') huh
private lemma rem2_succAbove_left {d : ℕ} (h : Fin (d + 2)) (u' : Fin (d + 1)) :
    rem2 (h.succAbove u') h = h.succAbove ∘ u'.succAbove := by
  rw [rem2]; split_ifs with hhu
  · exact strictMono_comp_succAbove_eq_of_swap
      (Classical.choose_spec (Fin.exists_succAbove_eq hhu)) rfl
  · exact absurd (Fin.succAbove_ne h u').symm hhu
private lemma two_mul_sum_combG_eq {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R)
    (q : α → α → R) {c : ℕ} (sub : Fin (c + 1) → α × α) :
    2 * (∑ u : Fin (c + 1), combG s t q (Fin.cons (sub u) (sub ∘ u.succAbove))) =
      ∑ h : Fin (c + 1),
        ((2 * t (sub h).1 - 1) * combF s t q (sub h).2 (sub ∘ h.succAbove) -
         (2 * t (sub h).2 - 1) * combF s t q (sub h).1 (sub ∘ h.succAbove)) := by
  rcases c with _ | d
  · rw [Fin.sum_univ_one, Fin.sum_univ_one, combF_zero, combF_zero]; simp only [mul_zero, sub_self]
    rw [show sub 0 = ((sub 0).1, (sub 0).2) from rfl, combG_cons_eq, combGCal_zero_eq,
      combGCal_zero_eq]; ring
  · let Φ (u h : Fin (d + 2)) : R :=
      let rem := sub ∘ rem2 u h
      ((2 * t (sub h).1 - 1) * combZTilde s t q (Fin.cons ((sub u).1, (sub h).2) rem) -
       (2 * t (sub h).2 - 1) * combZTilde s t q (Fin.cons ((sub u).1, (sub h).1) rem)) *
        (2 * t (sub u).2 - 1) -
      ((2 * t (sub h).1 - 1) * combZTilde s t q (Fin.cons ((sub u).2, (sub h).2) rem) -
       (2 * t (sub h).2 - 1) * combZTilde s t q (Fin.cons ((sub u).2, (sub h).1) rem)) *
        (2 * t (sub u).1 - 1)
    have hsum : (∑ u : Fin (d + 2), combG s t q (Fin.cons (sub u) (sub ∘ u.succAbove))) =
        ∑ u : Fin (d + 2), ∑ h' : Fin (d + 1), Φ u (u.succAbove h') :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [show sub u = ((sub u).1, (sub u).2) from rfl, combG_cons_eq, combGCal_succ_eq,
          combGCal_succ_eq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun h' _ ↦ ?_
        dsimp only [Φ, Function.comp_apply]; rw [rem2_succAbove_right]; rfl
    rw [two_mul, hsum]; conv_lhs => arg 2; rw [sum_succAbove_swap Φ]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Finset.sum_add_distrib, combF_succ, combF_succ, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    dsimp only [Φ, Function.comp_apply]
    rw [rem2_succAbove_right, rem2_succAbove_left]; simp only [Function.comp_assoc]; ring
private lemma sum_combH_combG_reindex {α R : Type*} [CommRing R] (s : α → α → R) (t : α → R)
    (q : α → α → R) {m : ℕ} (j : Fin (m + 1)) (y : α) (rest : Fin (m + 1) → α × α) :
    (∑ l : Fin (m + 1), ∑ S : {S : Finset (Fin m) // S.card = j.1},
      combH s t q y ((rest ∘ l.succAbove) ∘ subIdx S.1 S.2) *
        combG s t q (Fin.cons (rest l)
          ((rest ∘ l.succAbove) ∘ subIdx S.1ᶜ (compl_card_of_eq S.2)))) =
    ∑ T : {T : Finset (Fin (m + 1)) // T.card = j.1}, combH s t q y (rest ∘ subIdx T.1 T.2) *
      ∑ u : Fin (m - j.1 + 1), combG s t q (Fin.cons
        ((rest ∘ subIdx T.1ᶜ (by rw [compl_card_of_eq T.2]; omega)) u)
        ((rest ∘ subIdx T.1ᶜ (by rw [compl_card_of_eq T.2]; omega)) ∘ u.succAbove)) := by
  have hc_of {T : Finset (Fin (m + 1))} (hT : T.card = j.1) : Tᶜ.card = m - j.1 + 1 := by
    rw [compl_card_of_eq hT]; omega
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (f := fun p : Fin (m + 1) × {S : Finset (Fin m) // S.card = j.1} ↦
      combH s t q y ((rest ∘ p.1.succAbove) ∘ subIdx p.2.1 p.2.2) *
        combG s t q (Fin.cons (rest p.1)
          ((rest ∘ p.1.succAbove) ∘ subIdx p.2.1ᶜ (compl_card_of_eq p.2.2)))),
    ← Fintype.sum_prod_type (f := fun q' :
        {T : Finset (Fin (m + 1)) // T.card = j.1} × Fin (m - j.1 + 1) ↦
      combH s t q y (rest ∘ subIdx q'.1.1 q'.1.2) * combG s t q (Fin.cons
        ((rest ∘ subIdx q'.1.1ᶜ (by rw [compl_card_of_eq q'.1.2]; omega)) q'.2)
        ((rest ∘ subIdx q'.1.1ᶜ (by rw [compl_card_of_eq q'.1.2]; omega)) ∘ q'.2.succAbove)))]
  refine Finset.sum_bij (fun p _ ↦
    let T₁ := p.2.1.image p.1.succAbove
    have hT₁ : T₁.card = j.1 :=
      (Finset.card_image_of_injective _ Fin.succAbove_right_injective).trans p.2.2
    have hl : p.1 ∈ T₁ᶜ := Finset.mem_compl.mpr fun hm ↦ by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm; exact Fin.succAbove_ne p.1 a ha
    (⟨T₁, hT₁⟩, (T₁ᶜ.orderIsoOfFin (hc_of hT₁)).symm ⟨p.1, hl⟩))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun ⟨l₁, S₁, hS₁⟩ _ ⟨l₂, S₂, hS₂⟩ _ heq ↦ by
      have hT : S₁.image l₁.succAbove = S₂.image l₂.succAbove :=
        congrArg Subtype.val (congrArg Prod.fst heq)
      have hl : l₁ = l₂ := by
        have hval := congrArg (fun q : {T : Finset (Fin (m + 1)) // T.card = j.1} ×
            Fin (m - j.1 + 1) ↦ (q.1.1ᶜ.orderIsoOfFin (hc_of q.1.2) q.2).1) heq
        dsimp only at hval
        rwa [congrArg Subtype.val (OrderIso.apply_symm_apply _ _),
          congrArg Subtype.val (OrderIso.apply_symm_apply _ _)] at hval
      subst hl
      exact Prod.ext rfl (Subtype.ext (Finset.image_injective Fin.succAbove_right_injective hT)))
    (fun q' _ ↦ by
      rcases q' with ⟨⟨T, hT⟩, u⟩
      let l := subIdx Tᶜ (hc_of hT) u
      have hl_not : l ∉ T := Finset.mem_compl.mp (Tᶜ.orderIsoOfFin (hc_of hT) u).2
      let S₁ : Finset (Fin m) := Finset.univ.filter fun a ↦ l.succAbove a ∈ T
      have himg : S₁.image l.succAbove = T := by
        ext x; simp only [S₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ?_⟩
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (fun h : x = l ↦ hl_not (h ▸ hx))
        exact ⟨a, hx, rfl⟩
      have hS₁ : S₁.card = j.1 := by
        rw [← Finset.card_image_of_injective _ Fin.succAbove_right_injective, himg, hT]
      refine ⟨(l, ⟨S₁, hS₁⟩), Finset.mem_univ _, Prod.ext (Subtype.ext himg) ?_⟩
      exact orderIsoOfFin_symm_eq_of_val _ (hc_of hT) (by rw [himg]) _ u rfl)
    fun ⟨l, S, hS⟩ _ ↦ ?_
  dsimp only; set T₁ := S.image l.succAbove
  have hT₁ : T₁.card = j.1 :=
    (Finset.card_image_of_injective _ Fin.succAbove_right_injective).trans hS
  have hl : l ∈ T₁ᶜ := Finset.mem_compl.mpr fun hm ↦ by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm; exact Fin.succAbove_ne l a ha
  set u := (T₁ᶜ.orderIsoOfFin (hc_of hT₁)).symm ⟨l, hl⟩
  have hlu : subIdx T₁ᶜ (hc_of hT₁) u = l :=
    congrArg Subtype.val ((T₁ᶜ.orderIsoOfFin (hc_of hT₁)).apply_symm_apply ⟨l, hl⟩)
  have heq1 : l.succAbove ∘ subIdx S hS = subIdx T₁ hT₁ :=
    ((Fin.strictMono_succAbove l).comp (strictMono_subIdx S hS)).range_inj_of_wellFoundedLT
      (strictMono_subIdx T₁ hT₁) |>.mp (by
        rw [Set.range_comp, range_subIdx, range_subIdx]
        change l.succAbove '' (S : Set (Fin m)) = ((S.image l.succAbove : Finset _) : Set _)
        exact Finset.coe_image.symm)
  have heq2 : l.succAbove ∘ subIdx Sᶜ (compl_card_of_eq hS) =
      subIdx T₁ᶜ (hc_of hT₁) ∘ u.succAbove :=
    ((Fin.strictMono_succAbove l).comp (strictMono_subIdx Sᶜ _)).range_inj_of_wellFoundedLT
      ((strictMono_subIdx T₁ᶜ (hc_of hT₁)).comp (Fin.strictMono_succAbove u)) |>.mp (by
        ext x; simp only [Set.mem_range, Function.comp_apply]
        have hLHS : (∃ r, l.succAbove (subIdx Sᶜ (compl_card_of_eq hS) r) = x) ↔
            x ∈ T₁ᶜ ∧ x ≠ l := by
          refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨hxT, hxl⟩ ↦ ?_⟩
          · rw [← hr]; refine ⟨Finset.mem_compl.mpr fun hm ↦ ?_, Fin.succAbove_ne l _⟩
            obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hm
            exact Finset.mem_compl.mp (Sᶜ.orderIsoOfFin _ r).2
              (Fin.succAbove_right_injective he ▸ ha)
          · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxl
            have ha' : a ∈ Set.range (subIdx Sᶜ (compl_card_of_eq hS)) := by
              rw [range_subIdx]; exact Finset.mem_coe.mpr (Finset.mem_compl.mpr fun haS ↦
                Finset.mem_compl.mp hxT (Finset.mem_image_of_mem _ haS))
            obtain ⟨r, hr⟩ := ha'; exact ⟨r, congrArg l.succAbove hr⟩
        have hRHS : (∃ v, subIdx T₁ᶜ (hc_of hT₁) (u.succAbove v) = x) ↔ x ∈ T₁ᶜ ∧ x ≠ l := by
          refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨hxT, hxl⟩ ↦ ?_⟩
          · rw [← hv]; exact ⟨(T₁ᶜ.orderIsoOfFin _ _).2, fun h ↦ Fin.succAbove_ne u v
              ((strictMono_subIdx T₁ᶜ (hc_of hT₁)).injective (h.trans hlu.symm))⟩
          · have hx' : x ∈ Set.range (subIdx T₁ᶜ (hc_of hT₁)) := by
              rw [range_subIdx]; exact Finset.mem_coe.mpr hxT
            obtain ⟨w, rfl⟩ := hx'
            obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq (fun hwu : w = u ↦ hxl (hwu ▸ hlu))
            exact ⟨v, rfl⟩
        exact hLHS.trans hRHS.symm)
  change combH s t q y (rest ∘ (l.succAbove ∘ subIdx S hS)) *
      combG s t q (Fin.cons (rest l) (rest ∘ (l.succAbove ∘ subIdx Sᶜ (compl_card_of_eq hS)))) =
    combH s t q y (rest ∘ subIdx T₁ hT₁) * combG s t q (Fin.cons (rest (subIdx T₁ᶜ (hc_of hT₁) u))
      (rest ∘ (subIdx T₁ᶜ (hc_of hT₁) ∘ u.succAbove)))
  rw [heq1, heq2, hlu]

lemma combF_eq_zero {α R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    {s : α → α → R} (hs : ∀ x y, s y x = -s x y) (t : α → R) {q : α → α → R}
    {m : ℕ} (y : α) (rest : Fin m → α × α)
    (hy : ElemCompat q y rest) (hrest : OffDiagCompat q rest) : combF s t q y rest = 0 := by
  induction m using Nat.strongRecOn generalizing y with
  | ind m ih =>
    rcases m with _ | n
    · exact combF_zero s t q y rest
    · rw [combF_succ]
      have hstep (l : Fin (n + 1)) :
          (combZTilde s t q (Fin.cons ((rest l).1, y) (rest ∘ l.succAbove)) +
            combZTilde s t q (Fin.cons (y, (rest l).1) (rest ∘ l.succAbove))) *
              (2 * t (rest l).2 - 1) -
           (combZTilde s t q (Fin.cons ((rest l).2, y) (rest ∘ l.succAbove)) +
            combZTilde s t q (Fin.cons (y, (rest l).2) (rest ∘ l.succAbove))) *
              (2 * t (rest l).1 - 1) =
          ∑ j : Fin (n + 1), (-1 : R) ^ (j.1 + 1) *
            ∑ S : {S : Finset (Fin n) // S.card = j.1},
              combH s t q y ((rest ∘ l.succAbove) ∘ subIdx S.1 S.2) *
                combG s t q (Fin.cons (rest l)
                  ((rest ∘ l.succAbove) ∘ subIdx S.1ᶜ (compl_card_of_eq S.2))) := by
        have hl12 := elemCompat_of_offDiagCompat_succAbove hrest l
        have hrl := offDiagCompat_comp hrest (Fin.strictMono_succAbove l).injective
        have hyl := elemCompat_comp hy l.succAbove
        rw [combZTilde_add_swap hs t (rest l).1 y (rest ∘ l.succAbove)
            (offDiagCompat_cons hl12.1 hyl hrl) (fun _ ↦ compat_symm (hy l).1),
          combZTilde_add_swap hs t (rest l).2 y (rest ∘ l.succAbove)
            (offDiagCompat_cons hl12.2 hyl hrl) (fun _ ↦ compat_symm (hy l).2),
          Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [combZSplit_cons_eq, combZSplit_cons_eq, mul_assoc, mul_assoc, ← mul_sub,
          Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [mul_assoc, mul_assoc, ← mul_sub, ← combG_cons_eq]
      simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp_rw [← Finset.mul_sum]; rw [sum_combH_combG_reindex]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun T _ ↦ mul_eq_zero_of_right _ ?_)
      have hTc : T.1ᶜ.card = n - j.1 + 1 := by rw [compl_card_of_eq T.2]; omega
      let sub : Fin (n - j.1 + 1) → α × α := rest ∘ subIdx T.1ᶜ hTc
      have hsub := offDiagCompat_comp hrest (strictMono_subIdx T.1ᶜ hTc).injective
      refine h2.mul_right_eq_zero.mp ?_
      change 2 * (∑ u : Fin (n - j.1 + 1), combG s t q (Fin.cons (sub u) (sub ∘ u.succAbove))) = 0
      rw [two_mul_sum_combG_eq]; refine Finset.sum_eq_zero fun h _ ↦ ?_
      have hh := elemCompat_of_offDiagCompat_succAbove hsub h
      have hsubh := offDiagCompat_comp hsub (Fin.strictMono_succAbove h).injective
      rw [ih (n - j.1) (by omega) (sub h).2 (sub ∘ h.succAbove) hh.2 hsubh,
        ih (n - j.1) (by omega) (sub h).1 (sub ∘ h.succAbove) hh.1 hsubh]; ring

/-- Abstract combinatorial identity $W = 2^k Z$ over any commutative ring in which $2$ is a unit,
assuming $s$ is skew-symmetric and $q(a, b) + q(b, a) = -1$ on distinct pair indices $i \neq j$. -/
theorem lemma_GEQ_abstract {α R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    {s : α → α → R} (hs : ∀ x y, s y x = -s x y) (t : α → R) {q : α → α → R}
    {k : ℕ} [NeZero k] (p : Fin k → α × α) (hp : OffDiagCompat q p) :
    combW s t q p = (2 : R) ^ k * combZ s t q p := by
  have hmain : ∀ (d : ℕ) (p' : Fin (d + 1) → α × α), OffDiagCompat q p' →
      combW s t q p' = (2 : R) ^ (d + 1) * combZ s t q p' := fun d ↦ by
    induction d with
    | zero => intro p' _; rw [pow_one]; exact combW_eq_two_mul_combZ_one hs t q p'
    | succ m ih =>
      intro p' hp'
      have hp_eq : Fin.cons ((p' 0).1, (p' 0).2) (Fin.tail p') = p' := Fin.cons_self_tail p'
      rw [← hp_eq] at hp' ⊢
      have hx₀ := elemCompat_of_offDiagCompat_cons_fst hp'
      have hy₀ := elemCompat_of_offDiagCompat_cons_snd hp'
      have hrest := offDiagCompat_comp (hp_eq ▸ hp') (Fin.strictMono_succ).injective
      have hsub := combW_sub_pow_two_mul_combZ hs t (p' 0).1 (p' 0).2 (Fin.tail p') hx₀
        ih hrest hy₀
      rw [combF_eq_zero h2 hs t (p' 0).2 (Fin.tail p') hy₀ hrest, mul_zero] at hsub
      exact sub_eq_zero.mp hsub
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k); exact hmain d p hp

end AppendixProof

end Papers.arxiv_2506_00451

end
