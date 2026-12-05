module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Alhussein, "A New Approach to
   Defining Cochain Complexes for Tri-dendriform algebra", arXiv:2512.19322 (v1),
   https://arxiv.org/abs/2512.19322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_19322.TriDendriformBimodule
public import TauCeti.LinearAlgebra.Multilinear.Curry

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Data.Fin.Tuple.Basic

/-!
# The Loday–Ronco Tri-dendriform Coboundary Operator

Let $R$ be a commutative semiring, $B$ an $R$-module equipped with a tri-dendriform algebra
structure `T : TridendriformAlgebra R B`, and $N$ an $R$-module (`AddCommGroup N`) equipped with a
tri-dendriform bimodule structure `M : Bimodule T N`. This module constructs the Loday–Ronco
tri-dendriform coboundary operator
$$\delta_{\mathrm{tri}}^n : C^n_{\mathrm{tri}}(B, N) \longrightarrow C^{n+1}_{\mathrm{tri}}(B, N)$$
from its index-contraction maps and left, interior, and right coface maps, and proves its explicit
component formulas in degrees $0$ and $1$.

## Main declarations

- `Papers.«arxiv-2512.19322».contractIdx`,
  `Papers.«arxiv-2512.19322».contractNonemptyFinset`,
  `Papers.«arxiv-2512.19322».preimage_succ_nonempty`,
  `Papers.«arxiv-2512.19322».preimage_castSucc_nonempty`: monotone adjacent index contraction
  `Fin (n + 1) → Fin n`, induced contraction on `NonemptyFinset`, and nonemptiness of shifted
  preimages.
- `Papers.«arxiv-2512.19322».compContractNth`,
  `Papers.«arxiv-2512.19322».leftCoface`, `Papers.«arxiv-2512.19322».innerOp`,
  `Papers.«arxiv-2512.19322».innerCoface`, `Papers.«arxiv-2512.19322».rightCoface`: multilinear
  adjacent contraction and the left, interior, and right Loday–Ronco coface maps.
- `Papers.«arxiv-2512.19322».coboundary`,
  `Papers.«arxiv-2512.19322».coboundary_zero`,
  `Papers.«arxiv-2512.19322».coboundary_one_idxPrec`,
  `Papers.«arxiv-2512.19322».coboundary_one_idxSucc`,
  `Papers.«arxiv-2512.19322».coboundary_one_idxDot`: the tri-dendriform coboundary linear map
  $\delta_{\mathrm{tri}}^n$ and its degree-$0$ and degree-$1$ component formulas.

## Source correspondence

- `main__2_.tex` (`arXiv:2512.19322v1`):
  - Section III, proof of Theorem 6, degree-$1$ coboundary formulas across
    $I = \{1\}, \{2\}, \{1, 2\}$ (lines 432–451): `coboundary_one_idxPrec`,
    `coboundary_one_idxSucc`, `coboundary_one_idxDot`.
  - Section III, proof of Theorem 6, general coface decomposition
    $T_0 + \sum_{i=1}^n T_i + T_{n+1}$ and extraction of $\delta_{\mathrm{tri}}^n$
    (lines 729–834): `contractIdx`, `contractNonemptyFinset`, `leftCoface`, `innerOp`,
    `innerCoface`, `rightCoface`, `coboundary`.
-/

public section

namespace Papers.arxiv_2512_19322

open TridendriformAlgebra

/-! ### 1. Tuple contraction helpers -/

section TupleHelpers

variable {B : Type*}

private def natContractPos (j k : ℕ) : ℕ := if k ≤ j then k else k - 1

private lemma natContractPos_lt {n j k : ℕ} (hj : j < n) (hk : k < n + 1) :
    natContractPos j k < n := by
  simp only [natContractPos]
  split_ifs <;> omega

private def natContractOp (op : B → B → B) (j : ℕ) (b : ℕ → B) (m : ℕ) : B :=
  if m < j then b m else if m = j then op (b m) (b (m + 1)) else b (m + 1)

private lemma contractNth_comp_val_op {n : ℕ} (j : Fin n) (op : B → B → B) (b : ℕ → B) :
    Fin.contractNth j.castSucc op (fun k : Fin (n + 1) ↦ b k) =
      fun m : Fin n ↦ natContractOp op j b m := by
  funext m
  simp only [Fin.contractNth, Fin.val_castSucc, Fin.val_succ, natContractOp]

private lemma natContractOp_update_of_ne {j k m : ℕ} (op : B → B → B)
    (hm : m ≠ natContractPos j k) (b : ℕ → B) (x : B) :
    natContractOp op j (Function.update b k x) m = natContractOp op j b m := by
  simp only [natContractOp, natContractPos, Function.update_apply] at hm ⊢
  split_ifs at hm ⊢ <;> first | omega | rfl

private lemma contractNth_update_comp_val_op {n : ℕ} (j : Fin n) (op : B → B → B) (b : ℕ → B)
    (k : Fin (n + 1)) (x : B) :
    Fin.contractNth j.castSucc op (Function.update (fun m : Fin (n + 1) ↦ b m) k x) =
      Function.update (fun m : Fin n ↦ natContractOp op j b m)
        ⟨natContractPos j k, natContractPos_lt j.2 k.2⟩
        (natContractOp op j (Function.update b k x) (natContractPos j k)) := by
  have hupd : Function.update (fun m : Fin (n + 1) ↦ b m) k x =
      fun m : Fin (n + 1) ↦ Function.update b k x m :=
    (Function.update_comp_eq_of_injective b Fin.val_injective k x).symm
  rw [hupd, contractNth_comp_val_op]
  funext m
  by_cases hm : (m : ℕ) = natContractPos j k
  · obtain rfl : m = ⟨natContractPos j k, natContractPos_lt j.2 k.2⟩ := Fin.ext hm
    rw [Function.update_self]
  · rw [Function.update_of_ne (fun h ↦ hm (congrArg Fin.val h)), natContractOp_update_of_ne op hm]

private lemma fin1_tail_eq (b : Fin 2 → B) : Fin.tail b = fun _ : Fin 1 ↦ b 1 :=
  funext fun k ↦ by rw [Subsingleton.elim k 0]; rfl

private lemma fin1_init_eq (b : Fin 2 → B) : Fin.init b = fun _ : Fin 1 ↦ b 0 :=
  funext fun k ↦ by rw [Subsingleton.elim k 0]; rfl

private lemma fin1_contractNth_eq (op : B → B → B) (b : Fin 2 → B) :
    Fin.contractNth (0 : Fin 1).castSucc op b = fun _ : Fin 1 ↦ op (b 0) (b 1) :=
  funext fun k ↦ by rw [Subsingleton.elim k 0]; rfl

private lemma contractNth_update_op {n : ℕ} (j : Fin n) (op₁ op₂ : B → B → B)
    (b : Fin (n + 1) → B) :
    Function.update (Fin.contractNth j.castSucc op₁ b) j (op₂ (b j.castSucc) (b j.succ)) =
      Fin.contractNth j.castSucc op₂ b := by
  funext k
  by_cases hk : k = j
  · subst hk; rw [Function.update_self, Fin.contractNth_apply_of_eq _ _ _ _ rfl]
  · rw [Function.update_of_ne hk]
    rcases lt_trichotomy (k : ℕ) (j.castSucc : ℕ) with hlt | heq | hgt
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ hlt, Fin.contractNth_apply_of_lt _ _ _ _ hlt]
    · exact absurd (Fin.ext (by simpa using heq)) hk
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ hgt, Fin.contractNth_apply_of_gt _ _ _ _ hgt]

end TupleHelpers

/-! ### 2. Monotone index contraction on `NonemptyFinset` -/

section IndexContraction

/-- Monotone index contraction map `Fin (n + 1) → Fin n` merging `j.castSucc` and `j.succ` into
`j` and shifting indices above `j` down by $1$. -/
@[expose]
def contractIdx {n : ℕ} (j : Fin n) (r : Fin (n + 1)) : Fin n :=
  ⟨if r.val ≤ j.val then r.val else r.val - 1, by
    have hj := j.isLt
    have hr := r.isLt
    split_ifs <;> omega⟩

theorem contractIdx_def {n : ℕ} (j : Fin n) (r : Fin (n + 1)) :
    contractIdx j r = ⟨if r.val ≤ j.val then r.val else r.val - 1, by
      have hj := j.isLt; have hr := r.isLt; split_ifs <;> omega⟩ := by rfl

@[simp, grind =]
theorem contractIdx_val_of_le {n : ℕ} (j : Fin n) {r : Fin (n + 1)} (hr : r.val ≤ j.val) :
    (contractIdx j r).val = r.val := by
  simp [contractIdx, hr]

@[simp, grind =]
theorem contractIdx_val_of_gt {n : ℕ} (j : Fin n) {r : Fin (n + 1)} (hr : j.val < r.val) :
    (contractIdx j r).val = r.val - 1 := by
  have hnot : ¬ r.val ≤ j.val := not_le.mpr hr
  simp [contractIdx, hnot]

@[simp, grind =]
theorem contractIdx_castSucc {n : ℕ} (j : Fin n) :
    contractIdx j j.castSucc = j := by
  ext
  simp [contractIdx]

@[simp, grind =]
theorem contractIdx_succ {n : ℕ} (j : Fin n) :
    contractIdx j j.succ = j := by
  ext
  simp [contractIdx]

@[simp, grind =]
theorem contractIdx_succAbove {n : ℕ} (j : Fin n) (s : Fin n) :
    contractIdx j (j.succ.succAbove s) = s := by
  ext
  by_cases hs : s.castSucc < j.succ
  · rw [Fin.succAbove_of_castSucc_lt _ _ hs]
    have hlt : s.val < j.val + 1 := by simpa [Fin.lt_def] using hs
    have hle : s.val ≤ j.val := Nat.le_of_lt_succ hlt
    simp [contractIdx, hle]
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hs)]
    have hge : j.val + 1 ≤ s.val := by simpa [Fin.le_def] using not_lt.mp hs
    have hgt : ¬ (s.val + 1 ≤ j.val) := by omega
    simp [contractIdx, hgt]

/-- Fiber of `contractIdx j` over `j`: an index `r : Fin (n + 1)` contracts to `j` if and only if
`r = j.castSucc` or `r = j.succ`. -/
theorem contractIdx_eq_self_iff {n : ℕ} (j : Fin n) (r : Fin (n + 1)) :
    contractIdx j r = j ↔ r = j.castSucc ∨ r = j.succ := by
  constructor
  · intro h
    have hval : (contractIdx j r).val = j.val := congrArg Fin.val h
    simp only [contractIdx] at hval
    split_ifs at hval with hle
    · exact Or.inl (Fin.ext hval)
    · exact Or.inr (Fin.ext (by simp only [Fin.val_succ]; omega))
  · rintro (rfl | rfl) <;> simp

/-- Fiber of `contractIdx j` away from `j`: for `s ≠ j`, an index `r : Fin (n + 1)` contracts to
`s` if and only if `r = j.succ.succAbove s`. -/
theorem contractIdx_eq_of_ne_iff {n : ℕ} (j : Fin n) {s : Fin n} (hs : s ≠ j)
    (r : Fin (n + 1)) :
    contractIdx j r = s ↔ r = j.succ.succAbove s := by
  constructor
  · intro h
    by_cases hrs : r = j.succ
    · subst hrs
      exact absurd ((contractIdx_succ j).symm.trans h).symm hs
    · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hrs
      rw [contractIdx_succAbove] at h
      rw [h]
  · rintro rfl
    exact contractIdx_succAbove j s

/-- Image of a nonempty subset `K : NonemptyFinset (n + 1)` under `contractIdx j`. -/
@[expose]
def contractNonemptyFinset {n : ℕ} (j : Fin n) (K : NonemptyFinset (n + 1)) : NonemptyFinset n :=
  ⟨K.1.image (contractIdx j), K.2.image _⟩

theorem contractNonemptyFinset_def {n : ℕ} (j : Fin n) (K : NonemptyFinset (n + 1)) :
    contractNonemptyFinset j K = ⟨K.1.image (contractIdx j), K.2.image _⟩ := by rfl

@[simp, grind =]
theorem contractNonemptyFinset_val {n : ℕ} (j : Fin n) (K : NonemptyFinset (n + 1)) :
    (contractNonemptyFinset j K).1 = K.1.image (contractIdx j) := by rfl

/-- The contracted index `j` belongs to `contractNonemptyFinset j K` if and only if `j.castSucc`
or `j.succ` belongs to `K`. -/
theorem mem_contractNonemptyFinset_self_iff {n : ℕ} (j : Fin n) (K : NonemptyFinset (n + 1)) :
    j ∈ (contractNonemptyFinset j K).1 ↔ j.castSucc ∈ K.1 ∨ j.succ ∈ K.1 := by
  simp only [contractNonemptyFinset_val, Finset.mem_image, contractIdx_eq_self_iff]
  constructor
  · rintro ⟨r, hr, rfl | rfl⟩
    · exact Or.inl hr
    · exact Or.inr hr
  · rintro (h | h)
    · exact ⟨j.castSucc, h, Or.inl rfl⟩
    · exact ⟨j.succ, h, Or.inr rfl⟩

/-- An index `s ≠ j` belongs to `contractNonemptyFinset j K` if and only if `j.succ.succAbove s`
belongs to `K`. -/
theorem mem_contractNonemptyFinset_of_ne_iff {n : ℕ} (j : Fin n) (K : NonemptyFinset (n + 1))
    {s : Fin n} (hs : s ≠ j) :
    s ∈ (contractNonemptyFinset j K).1 ↔ j.succ.succAbove s ∈ K.1 := by
  simp only [contractNonemptyFinset_val, Finset.mem_image, contractIdx_eq_of_ne_iff j hs]
  exact ⟨fun ⟨_, hr, h⟩ ↦ h ▸ hr, fun h ↦ ⟨j.succ.succAbove s, h, rfl⟩⟩

/-- Contracting the image of `I` under `j.succ.succAbove` at `j` recovers `I`. -/
@[simp, grind =]
theorem contractNonemptyFinset_image_succAbove {n : ℕ} (j : Fin n) (I : NonemptyFinset n) :
    contractNonemptyFinset j ⟨I.1.image j.succ.succAbove, I.2.image _⟩ = I := by
  apply Subtype.ext
  ext s
  simp only [contractNonemptyFinset_val, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hst⟩
    rw [contractIdx_succAbove] at hst
    exact hst ▸ ht
  · intro hs
    exact ⟨j.succ.succAbove s, ⟨s, hs, rfl⟩, contractIdx_succAbove j s⟩

/-- Contracting `insert j.succ (I.1.image j.succ.succAbove)` at `j` recovers `I` whenever
`j ∈ I.1`. -/
theorem contractNonemptyFinset_insert_succ_image {n : ℕ} (j : Fin n) {I : NonemptyFinset n}
    (hj : j ∈ I.1) :
    contractNonemptyFinset j
      ⟨insert j.succ (I.1.image j.succ.succAbove), Finset.insert_nonempty _ _⟩ = I := by
  apply Subtype.ext
  ext s
  simp only [contractNonemptyFinset_val, Finset.image_insert, contractIdx_succ, Finset.mem_insert,
    Finset.mem_image]
  constructor
  · rintro (rfl | ⟨_, ⟨t, ht, rfl⟩, hst⟩)
    · exact hj
    · rw [contractIdx_succAbove] at hst
      exact hst ▸ ht
  · intro hs
    exact Or.inr ⟨j.succ.succAbove s, ⟨s, hs, rfl⟩, contractIdx_succAbove j s⟩

/-- Contracting `insert j.succ ((I.1.erase j).image j.succ.succAbove)` at `j` recovers `I`
whenever `j ∈ I.1`. -/
theorem contractNonemptyFinset_insert_succ_image_erase {n : ℕ} (j : Fin n) {I : NonemptyFinset n}
    (hj : j ∈ I.1) :
    contractNonemptyFinset j
      ⟨insert j.succ ((I.1.erase j).image j.succ.succAbove), Finset.insert_nonempty _ _⟩ = I := by
  apply Subtype.ext
  ext s
  simp only [contractNonemptyFinset_val, Finset.image_insert, contractIdx_succ, Finset.mem_insert,
    Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨_, ⟨t, ⟨_, ht⟩, rfl⟩, hst⟩)
    · exact hj
    · rw [contractIdx_succAbove] at hst
      exact hst ▸ ht
  · intro hs
    by_cases hsj : s = j
    · exact Or.inl hsj
    · exact Or.inr ⟨j.succ.succAbove s, ⟨s, ⟨hsj, hs⟩, rfl⟩, contractIdx_succAbove j s⟩

/-- If `K : NonemptyFinset (n + 1)` is not the singleton `{0}`, its preimage under `Fin.succ` is
nonempty. -/
theorem preimage_succ_nonempty {n : ℕ} {K : NonemptyFinset (n + 1)} (h0 : K.1 ≠ {0}) :
    (K.1.preimage Fin.succ (Fin.succ_injective n).injOn).Nonempty := by
  rcases K.2 with ⟨x, hx⟩
  by_cases hx0 : x = 0
  · subst hx0
    have hex : ∃ y ∈ K.1, y ≠ 0 := by
      by_contra hno
      push Not at hno
      apply h0
      ext z
      simp only [Finset.mem_singleton]
      exact ⟨fun hz ↦ hno z hz, fun hz ↦ hz ▸ hx⟩
    rcases hex with ⟨y, hyK, hy0⟩
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hy0
    exact ⟨k, Finset.mem_preimage.mpr hyK⟩
  · obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hx0
    exact ⟨k, Finset.mem_preimage.mpr hx⟩

/-- If `K : NonemptyFinset (n + 1)` is not the singleton `{Fin.last n}`, its preimage under
`Fin.castSucc` is nonempty. -/
theorem preimage_castSucc_nonempty {n : ℕ} {K : NonemptyFinset (n + 1)}
    (hlast : K.1 ≠ {Fin.last n}) :
    (K.1.preimage Fin.castSucc (Fin.castSucc_injective n).injOn).Nonempty := by
  rcases K.2 with ⟨x, hx⟩
  by_cases hxl : x = Fin.last n
  · subst hxl
    have hex : ∃ y ∈ K.1, y ≠ Fin.last n := by
      by_contra hno
      push Not at hno
      apply hlast
      ext z
      simp only [Finset.mem_singleton]
      exact ⟨fun hz ↦ hno z hz, fun hz ↦ hz ▸ hx⟩
    rcases hex with ⟨y, hyK, hyl⟩
    obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hyl
    exact ⟨k, Finset.mem_preimage.mpr hyK⟩
  · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hxl
    exact ⟨k, Finset.mem_preimage.mpr hx⟩

end IndexContraction

/-! ### 3. Coface maps and the tri-dendriform coboundary -/

section Coboundary

variable {R B N : Type*} [CommSemiring R] [AddCommMonoid B] [Module R B]
  [AddCommGroup N] [Module R N]

private lemma natContractOp_update_add (op : B →ₗ[R] B →ₗ[R] B) (j k : ℕ) (b : ℕ → B)
    (x y : B) :
    natContractOp (fun u v ↦ op u v) j (Function.update b k (x + y)) (natContractPos j k) =
      natContractOp (fun u v ↦ op u v) j (Function.update b k x) (natContractPos j k) +
        natContractOp (fun u v ↦ op u v) j (Function.update b k y) (natContractPos j k) := by
  simp only [natContractOp, natContractPos, Function.update_apply]
  split_ifs <;> first | omega | simp [map_add]

private lemma natContractOp_update_smul (op : B →ₗ[R] B →ₗ[R] B) (j k : ℕ) (b : ℕ → B)
    (c : R) (x : B) :
    natContractOp (fun u v ↦ op u v) j (Function.update b k (c • x)) (natContractPos j k) =
      c • natContractOp (fun u v ↦ op u v) j (Function.update b k x) (natContractPos j k) := by
  simp only [natContractOp, natContractPos, Function.update_apply]
  split_ifs <;> first | omega | simp [map_smul]

/-- Precomposition of an $n$-multilinear map $B^n \to N$ with adjacent contraction at position
`j : Fin n` by an $R$-bilinear operation `op : B →ₗ[R] B →ₗ[R] B`. -/
def compContractNth {n : ℕ} (j : Fin n) (op : B →ₗ[R] B →ₗ[R] B) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ B) N →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ B) N where
  toFun φ :=
    { toFun a := φ (Fin.contractNth j.castSucc (fun x y ↦ op x y) a)
      map_update_add' := by
        intro dec a k x y
        obtain rfl : dec = instDecidableEqFin _ := Subsingleton.elim _ _
        obtain ⟨b, hb⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ a 0) a
        obtain rfl : a = fun m : Fin (n + 1) ↦ b m := hb.symm
        simp only [contractNth_update_comp_val_op, natContractOp_update_add,
          MultilinearMap.map_update_add]
      map_update_smul' := by
        intro dec a k c x
        obtain rfl : dec = instDecidableEqFin _ := Subsingleton.elim _ _
        obtain ⟨b, hb⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ a 0) a
        obtain rfl : a = fun m : Fin (n + 1) ↦ b m := hb.symm
        simp only [contractNth_update_comp_val_op, natContractOp_update_smul,
          MultilinearMap.map_update_smul] }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem compContractNth_apply {n : ℕ} (j : Fin n) (op : B →ₗ[R] B →ₗ[R] B)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ B) N) (b : Fin (n + 1) → B) :
    compContractNth j op φ b = φ (Fin.contractNth j.castSucc (fun x y ↦ op x y) b) := by rfl

/-- Additivity of `compContractNth` in the contracting bilinear operation. -/
theorem compContractNth_add {n : ℕ} (j : Fin n) (op₁ op₂ : B →ₗ[R] B →ₗ[R] B)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ B) N) (b : Fin (n + 1) → B) :
    compContractNth j (op₁ + op₂) φ b =
      compContractNth j op₁ φ b + compContractNth j op₂ φ b := by
  simp only [compContractNth_apply]
  rw [← contractNth_update_op j (fun x y ↦ op₁ x y) (fun x y ↦ (op₁ + op₂) x y) b,
    LinearMap.add_apply, LinearMap.add_apply, φ.map_update_add,
    contractNth_update_op j (fun x y ↦ op₁ x y) (fun x y ↦ op₁ x y) b,
    contractNth_update_op j (fun x y ↦ op₁ x y) (fun x y ↦ op₂ x y) b]

/-- Left Loday–Ronco tri-dendriform coface map for a nonempty subset `K` of `Fin (n + 1)`:
- if `K.1 = {0}`, sums `M.lprec (b 0) (g I' (Fin.tail b))` over all `I' : NonemptyFinset n`;
- if `0 ∉ K.1`, applies `M.lsucc (b 0)` to `g (Fin.succ ⁻¹' K.1) (Fin.tail b)`;
- if `0 ∈ K.1` and `K.1 ≠ {0}`, applies `M.ldot (b 0)` to `g (Fin.succ ⁻¹' K.1) (Fin.tail b)`. -/
noncomputable def leftCoface {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    (K : NonemptyFinset (n + 1)) :
    Cochain R B N n →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ B) N :=
  let mkL (lop : B →ₗ[R] N →ₗ[R] N) :
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ B) N →ₗ[R]
        MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ B) N :=
    (TauCeti.multilinearCurryFirstEquiv R (fun _ : Fin (n + 1) ↦ B) N).symm.toLinearMap ∘ₗ
      LinearMap.compMultilinearMapₗ R lop.flip
  if h0 : K.1 = {0} then
    ∑ I' : NonemptyFinset n, mkL M.lprec ∘ₗ LinearMap.proj I'
  else if (0 : Fin (n + 1)) ∉ K.1 then
    mkL M.lsucc ∘ₗ
      LinearMap.proj ⟨K.1.preimage Fin.succ (Fin.succ_injective n).injOn,
        preimage_succ_nonempty h0⟩
  else
    mkL M.ldot ∘ₗ
      LinearMap.proj ⟨K.1.preimage Fin.succ (Fin.succ_injective n).injOn,
        preimage_succ_nonempty h0⟩

theorem leftCoface_apply {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    (K : NonemptyFinset (n + 1)) (g : Cochain R B N n) (b : Fin (n + 1) → B) :
    leftCoface M K g b =
      if h0 : K.1 = {0} then
        ∑ I' : NonemptyFinset n, M.lprec (b 0) (g I' (Fin.tail b))
      else if (0 : Fin (n + 1)) ∉ K.1 then
        M.lsucc (b 0)
          (g ⟨K.1.preimage Fin.succ (Fin.succ_injective n).injOn, preimage_succ_nonempty h0⟩
            (Fin.tail b))
      else
        M.ldot (b 0)
          (g ⟨K.1.preimage Fin.succ (Fin.succ_injective n).injOn, preimage_succ_nonempty h0⟩
            (Fin.tail b)) := by
  dsimp only [leftCoface]
  split_ifs <;> simp

@[simp, grind =]
theorem leftCoface_of_eq_singleton_zero {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    {K : NonemptyFinset (n + 1)} (h0 : K.1 = {0}) (g : Cochain R B N n) (b : Fin (n + 1) → B) :
    leftCoface M K g b = ∑ I' : NonemptyFinset n, M.lprec (b 0) (g I' (Fin.tail b)) := by
  simp [leftCoface_apply, h0]

theorem leftCoface_of_zero_notMem {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    {K : NonemptyFinset (n + 1)} (hmem : (0 : Fin (n + 1)) ∉ K.1)
    (g : Cochain R B N n) (b : Fin (n + 1) → B) :
    leftCoface M K g b =
      M.lsucc (b 0)
        (g ⟨K.1.preimage Fin.succ (Fin.succ_injective n).injOn,
          preimage_succ_nonempty (fun h ↦ hmem (h ▸ Finset.mem_singleton_self 0))⟩
          (Fin.tail b)) := by
  have h0 : K.1 ≠ {0} := fun h ↦ hmem (h ▸ Finset.mem_singleton_self 0)
  simp [leftCoface_apply, h0, hmem]

theorem leftCoface_of_zero_mem_of_ne {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    {K : NonemptyFinset (n + 1)} (hmem : (0 : Fin (n + 1)) ∈ K.1) (h0 : K.1 ≠ {0})
    (g : Cochain R B N n) (b : Fin (n + 1) → B) :
    leftCoface M K g b =
      M.ldot (b 0)
        (g ⟨K.1.preimage Fin.succ (Fin.succ_injective n).injOn, preimage_succ_nonempty h0⟩
          (Fin.tail b)) := by
  simp [leftCoface_apply, h0, hmem]

/-- The interior bilinear operation on $B$ selected by `K : NonemptyFinset (n + 1)` and `j : Fin n`:
- `T.dot` if `j.castSucc ∈ K.1` and `j.succ ∈ K.1`,
- `T.prec` if `j.castSucc ∈ K.1` and `j.succ ∉ K.1`,
- `T.succ` if `j.castSucc ∉ K.1` and `j.succ ∈ K.1`,
- `T.totalMul` if `j.castSucc ∉ K.1` and `j.succ ∉ K.1`. -/
def innerOp (T : TridendriformAlgebra R B) {n : ℕ} (K : NonemptyFinset (n + 1)) (j : Fin n) :
    B →ₗ[R] B →ₗ[R] B :=
  if j.castSucc ∈ K.1 then
    if j.succ ∈ K.1 then T.dot else T.prec
  else
    if j.succ ∈ K.1 then T.succ else T.totalMul

theorem innerOp_def (T : TridendriformAlgebra R B) {n : ℕ} (K : NonemptyFinset (n + 1))
    (j : Fin n) :
    innerOp T K j =
      if j.castSucc ∈ K.1 then
        if j.succ ∈ K.1 then T.dot else T.prec
      else
        if j.succ ∈ K.1 then T.succ else T.totalMul := by rfl

theorem innerOp_of_mem_of_mem (T : TridendriformAlgebra R B) {n : ℕ} {K : NonemptyFinset (n + 1)}
    {j : Fin n} (hc : j.castSucc ∈ K.1) (hs : j.succ ∈ K.1) :
    innerOp T K j = T.dot := by simp [innerOp, hc, hs]

theorem innerOp_of_mem_of_notMem (T : TridendriformAlgebra R B) {n : ℕ}
    {K : NonemptyFinset (n + 1)} {j : Fin n} (hc : j.castSucc ∈ K.1) (hs : j.succ ∉ K.1) :
    innerOp T K j = T.prec := by simp [innerOp, hc, hs]

theorem innerOp_of_notMem_of_mem (T : TridendriformAlgebra R B) {n : ℕ}
    {K : NonemptyFinset (n + 1)} {j : Fin n} (hc : j.castSucc ∉ K.1) (hs : j.succ ∈ K.1) :
    innerOp T K j = T.succ := by simp [innerOp, hc, hs]

theorem innerOp_of_notMem_of_notMem (T : TridendriformAlgebra R B) {n : ℕ}
    {K : NonemptyFinset (n + 1)} {j : Fin n} (hc : j.castSucc ∉ K.1) (hs : j.succ ∉ K.1) :
    innerOp T K j = T.totalMul := by simp [innerOp, hc, hs]

/-- Interior Loday–Ronco tri-dendriform coface map at index `j : Fin n` for subset `K`, contracting
entries `j` and `j + 1` via `innerOp T K j` and evaluating at `contractNonemptyFinset j K`. -/
def innerCoface (T : TridendriformAlgebra R B) {n : ℕ} (K : NonemptyFinset (n + 1)) (j : Fin n) :
    Cochain R B N n →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ B) N :=
  compContractNth j (innerOp T K j) ∘ₗ LinearMap.proj (contractNonemptyFinset j K)

theorem innerCoface_def (T : TridendriformAlgebra R B) {n : ℕ} (K : NonemptyFinset (n + 1))
    (j : Fin n) :
    (innerCoface T K j :
      Cochain R B N n →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ B) N) =
      compContractNth j (innerOp T K j) ∘ₗ LinearMap.proj (contractNonemptyFinset j K) := by rfl

@[simp, grind =]
theorem innerCoface_apply (T : TridendriformAlgebra R B) {n : ℕ} (K : NonemptyFinset (n + 1))
    (j : Fin n) (g : Cochain R B N n) (b : Fin (n + 1) → B) :
    innerCoface T K j g b =
      g (contractNonemptyFinset j K)
        (Fin.contractNth j.castSucc (fun x y ↦ innerOp T K j x y) b) := by rfl

/-- Right Loday–Ronco tri-dendriform coface map for a nonempty subset `K` of `Fin (n + 1)`:
- if `K.1 = {Fin.last n}`, sums `M.rsucc (g I'' (Fin.init b)) (b (Fin.last n))` over all `I''`;
- if `Fin.last n ∉ K.1`, applies `M.rprec _ (b (Fin.last n))` to
  `g (Fin.castSucc ⁻¹' K.1) (Fin.init b)`;
- if `Fin.last n ∈ K.1` and `K.1 ≠ {Fin.last n}`, applies `M.rdot _ (b (Fin.last n))` to
  `g (Fin.castSucc ⁻¹' K.1) (Fin.init b)`. -/
noncomputable def rightCoface {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    (K : NonemptyFinset (n + 1)) :
    Cochain R B N n →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ B) N :=
  let mkR (rop : N →ₗ[R] B →ₗ[R] N) :
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ B) N →ₗ[R]
        MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ B) N :=
    (multilinearCurryRightEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ B) N).symm.toLinearMap ∘ₗ
      LinearMap.compMultilinearMapₗ R rop
  if hlast : K.1 = {Fin.last n} then
    ∑ I'' : NonemptyFinset n, mkR M.rsucc ∘ₗ LinearMap.proj I''
  else if Fin.last n ∉ K.1 then
    mkR M.rprec ∘ₗ
      LinearMap.proj ⟨K.1.preimage Fin.castSucc (Fin.castSucc_injective n).injOn,
        preimage_castSucc_nonempty hlast⟩
  else
    mkR M.rdot ∘ₗ
      LinearMap.proj ⟨K.1.preimage Fin.castSucc (Fin.castSucc_injective n).injOn,
        preimage_castSucc_nonempty hlast⟩

theorem rightCoface_apply {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    (K : NonemptyFinset (n + 1)) (g : Cochain R B N n) (b : Fin (n + 1) → B) :
    rightCoface M K g b =
      if hlast : K.1 = {Fin.last n} then
        ∑ I'' : NonemptyFinset n, M.rsucc (g I'' (Fin.init b)) (b (Fin.last n))
      else if Fin.last n ∉ K.1 then
        M.rprec
          (g ⟨K.1.preimage Fin.castSucc (Fin.castSucc_injective n).injOn,
              preimage_castSucc_nonempty hlast⟩
            (Fin.init b))
          (b (Fin.last n))
      else
        M.rdot
          (g ⟨K.1.preimage Fin.castSucc (Fin.castSucc_injective n).injOn,
              preimage_castSucc_nonempty hlast⟩
            (Fin.init b))
          (b (Fin.last n)) := by
  dsimp only [rightCoface]
  split_ifs <;> simp [multilinearCurryRightEquiv]

@[simp, grind =]
theorem rightCoface_of_eq_singleton_last {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    {K : NonemptyFinset (n + 1)} (hlast : K.1 = {Fin.last n})
    (g : Cochain R B N n) (b : Fin (n + 1) → B) :
    rightCoface M K g b =
      ∑ I'' : NonemptyFinset n, M.rsucc (g I'' (Fin.init b)) (b (Fin.last n)) := by
  simp [rightCoface_apply, hlast]

theorem rightCoface_of_last_notMem {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    {K : NonemptyFinset (n + 1)} (hmem : Fin.last n ∉ K.1)
    (g : Cochain R B N n) (b : Fin (n + 1) → B) :
    rightCoface M K g b =
      M.rprec
        (g ⟨K.1.preimage Fin.castSucc (Fin.castSucc_injective n).injOn,
            preimage_castSucc_nonempty
              (fun h ↦ hmem (h ▸ Finset.mem_singleton_self (Fin.last n)))⟩
          (Fin.init b))
        (b (Fin.last n)) := by
  have hlast : K.1 ≠ {Fin.last n} := fun h ↦ hmem (h ▸ Finset.mem_singleton_self (Fin.last n))
  simp [rightCoface_apply, hlast, hmem]

theorem rightCoface_of_last_mem_of_ne {T : TridendriformAlgebra R B} (M : Bimodule T N) {n : ℕ}
    {K : NonemptyFinset (n + 1)} (hmem : Fin.last n ∈ K.1) (hlast : K.1 ≠ {Fin.last n})
    (g : Cochain R B N n) (b : Fin (n + 1) → B) :
    rightCoface M K g b =
      M.rdot
        (g ⟨K.1.preimage Fin.castSucc (Fin.castSucc_injective n).injOn,
            preimage_castSucc_nonempty hlast⟩
          (Fin.init b))
        (b (Fin.last n)) := by
  simp [rightCoface_apply, hlast, hmem]

/-- The Loday–Ronco tri-dendriform coboundary
$\delta_{\mathrm{tri}}^n : C^n_{\mathrm{tri}}(B, N) \to_R C^{n+1}_{\mathrm{tri}}(B, N)$ with
coefficients in a tri-dendriform bimodule `M : Bimodule T N`. -/
noncomputable def coboundary {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    Cochain R B N n →ₗ[R] Cochain R B N (n + 1) :=
  LinearMap.pi fun K ↦
    leftCoface M K + (∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • innerCoface T K j) +
      (-1 : ℤ) ^ (n + 1) • rightCoface M K

theorem coboundary_def {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ) :
    coboundary M n =
      LinearMap.pi fun K ↦
        leftCoface M K + (∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • innerCoface T K j) +
          (-1 : ℤ) ^ (n + 1) • rightCoface M K := by rfl

@[simp, grind =]
theorem coboundary_apply {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ)
    (g : Cochain R B N n) (K : NonemptyFinset (n + 1)) :
    coboundary M n g K =
      leftCoface M K g + (∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • innerCoface T K j g) +
        (-1 : ℤ) ^ (n + 1) • rightCoface M K g := by
  simp [coboundary]

@[grind =]
theorem coboundary_apply_apply {T : TridendriformAlgebra R B} (M : Bimodule T N) (n : ℕ)
    (g : Cochain R B N n) (K : NonemptyFinset (n + 1)) (b : Fin (n + 1) → B) :
    coboundary M n g K b =
      leftCoface M K g b + (∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • innerCoface T K j g b) +
        (-1 : ℤ) ^ (n + 1) • rightCoface M K g b := by
  simp [coboundary]

/-! ### 4. Explicit coboundary formulas in degrees $0$ and $1$ -/

/-- In degree $0$, the tri-dendriform coboundary $\delta_{\mathrm{tri}}^0 : C^0_{\mathrm{tri}}(B, N)
\to_R C^1_{\mathrm{tri}}(B, N)$ is identically zero because `NonemptyFinset 0` is empty. -/
@[simp, grind =]
theorem coboundary_zero {T : TridendriformAlgebra R B} (M : Bimodule T N) :
    coboundary M 0 = 0 := by
  apply LinearMap.ext
  intro g
  rw [Subsingleton.elim g 0, map_zero, LinearMap.zero_apply]

private lemma coboundary_one_eval {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (g : Cochain R B N 1) (K : NonemptyFinset 2) (b : Fin 2 → B) :
    coboundary M 1 g K b =
      leftCoface M K g b - innerCoface T K 0 g b + rightCoface M K g b := by
  rw [coboundary_apply_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, Nat.reduceAdd,
    (show (-1 : ℤ) ^ 2 = 1 by decide), one_zsmul, sub_eq_add_neg]

/-- Degree-$1$ tri-dendriform coboundary at `idxPrec` ($\{0\}$):
$(\delta_{\mathrm{tri}}^1 g)(\{0\}; b_0, b_1) = b_0 \prec g(b_1) - g(b_0 \prec b_1)
+ g(b_0) \prec b_1$. -/
theorem coboundary_one_idxPrec {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (g : Cochain R B N 1) (b : Fin 2 → B) :
    coboundary M 1 g idxPrec b =
      M.lprec (b 0) (g default (fun _ ↦ b 1)) - g default (fun _ ↦ T.prec (b 0) (b 1)) +
        M.rprec (g default (fun _ ↦ b 0)) (b 1) := by
  rw [coboundary_one_eval, leftCoface_of_eq_singleton_zero M idxPrec_val, Finset.univ_unique,
    Finset.sum_singleton, fin1_tail_eq, innerCoface_apply,
    Subsingleton.elim (contractNonemptyFinset 0 idxPrec) default,
    innerOp_of_mem_of_notMem T (by decide) (by decide), fin1_contractNth_eq,
    rightCoface_of_last_notMem M (by decide), fin1_init_eq]
  exact congrArg (_ + ·)
    (congrArg (fun I ↦ M.rprec (g I (fun _ ↦ b 0)) (b 1)) (Subsingleton.elim _ default))

/-- Degree-$1$ tri-dendriform coboundary at `idxSucc` ($\{1\}$):
$(\delta_{\mathrm{tri}}^1 g)(\{1\}; b_0, b_1) = b_0 \succ g(b_1) - g(b_0 \succ b_1)
+ g(b_0) \succ b_1$. -/
theorem coboundary_one_idxSucc {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (g : Cochain R B N 1) (b : Fin 2 → B) :
    coboundary M 1 g idxSucc b =
      M.lsucc (b 0) (g default (fun _ ↦ b 1)) - g default (fun _ ↦ T.succ (b 0) (b 1)) +
        M.rsucc (g default (fun _ ↦ b 0)) (b 1) := by
  rw [coboundary_one_eval, leftCoface_of_zero_notMem M (by decide), fin1_tail_eq,
    innerCoface_apply, Subsingleton.elim (contractNonemptyFinset 0 idxSucc) default,
    innerOp_of_notMem_of_mem T (by decide) (by decide), fin1_contractNth_eq,
    rightCoface_of_eq_singleton_last M (by decide), Finset.univ_unique, Finset.sum_singleton,
    fin1_init_eq]
  exact congrArg (fun I ↦ M.lsucc (b 0) (g I (fun _ ↦ b 1)) - _ + _) (Subsingleton.elim _ default)

/-- Degree-$1$ tri-dendriform coboundary at `idxDot` ($\{0, 1\}$):
$(\delta_{\mathrm{tri}}^1 g)(\{0, 1\}; b_0, b_1) = b_0 \cdot g(b_1) - g(b_0 \cdot b_1)
+ g(b_0) \cdot b_1$. -/
theorem coboundary_one_idxDot {T : TridendriformAlgebra R B} (M : Bimodule T N)
    (g : Cochain R B N 1) (b : Fin 2 → B) :
    coboundary M 1 g idxDot b =
      M.ldot (b 0) (g default (fun _ ↦ b 1)) - g default (fun _ ↦ T.dot (b 0) (b 1)) +
        M.rdot (g default (fun _ ↦ b 0)) (b 1) := by
  rw [coboundary_one_eval, leftCoface_of_zero_mem_of_ne M (by decide) (by decide), fin1_tail_eq,
    innerCoface_apply, Subsingleton.elim (contractNonemptyFinset 0 idxDot) default,
    innerOp_of_mem_of_mem T (by decide) (by decide), fin1_contractNth_eq,
    rightCoface_of_last_mem_of_ne M (by decide) (by decide), fin1_init_eq]
  have h1 := Subsingleton.elim
    (⟨idxDot.1.preimage Fin.succ (Fin.succ_injective 1).injOn,
      preimage_succ_nonempty (by decide)⟩ : NonemptyFinset 1) default
  have h2 := Subsingleton.elim
    (⟨idxDot.1.preimage Fin.castSucc (Fin.castSucc_injective 1).injOn,
      preimage_castSucc_nonempty (by decide)⟩ : NonemptyFinset 1) default
  rw [h1, h2]
  rfl

end Coboundary

end Papers.arxiv_2512_19322
