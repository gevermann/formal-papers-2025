module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Dupre la Tour, Kaito Fujii,
   "Discrepancy And Fair Division For Non-Additive Valuations", arXiv:2509.16802,
   https://arxiv.org/abs/2509.16802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16802.Defs
public import Papers.arxiv_2509_16802.GroupCohomology

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barycentric Subdivision of Semi-Simplicial Sets and Mesh Shrinking

Constructs the iterated barycentric subdivision `sdIter m X` of any semi-simplicial set `X`
equipped with a free `G`-action `aX`:

- `SdSimplex X q`, `sd X`, and `sdFreeGAction aX`: one-step barycentric subdivision whose
  `q`-simplices are strictly increasing chains of faces of a top simplex.
- `subdivChain aX` and `subdivIterChain m aX`: `G`-equivariant, augmentation-preserving chain
  maps `C_*(X; R) → C_*(sdIter m X; R)` commuting with `sBdry`.
- `carrierDeg`, `carrierSimplex`, `vertexCoords`, and `pushSimplex`: explicit iterated barycentric
  coordinates of every vertex of `sdIter m X` inside a carrier simplex of `X`, satisfying
  `vertexCoords_mem_probSimplex`, face compatibility (`carrier_map_compat`), `G`-equivariance
  (`carrier_act`), and the `(D / (D + 1))^m` mesh-shrinking bound (`vertexCoords_l1_dist_le`).
-/

public section

namespace Papers.arxiv_2509_16802

open scoped BigOperators

/-! ### 1. Barycentric Subdivision `sd X` and Iterated Subdivision `sdIter m X` -/

/-- A `q`-simplex of the barycentric subdivision `sd X`: a strictly increasing chain of `q + 1`
simplices connected by coherent face embeddings. -/
structure SdSimplex (X : SemiSimplicialSet) (q : ℕ) where
  /-- Dimension of each simplex in the chain. -/
  deg : Fin (q + 1) → ℕ
  /-- Strict monotonicity of the dimensions. -/
  strictMono : StrictMono deg
  /-- The `i`-th simplex in the chain. -/
  simplex : ∀ i : Fin (q + 1), X.Simplex (deg i)
  /-- Coherent face embeddings from `i` into `j` for `i ≤ j`. -/
  emb : ∀ {i j : Fin (q + 1)}, i ≤ j → Fin (deg i + 1) ↪o Fin (deg j + 1)
  /-- Identity law on `emb`. -/
  emb_refl : ∀ i, emb (le_refl i) = RelEmbedding.refl (· ≤ ·)
  /-- Composition law on `emb`. -/
  emb_trans : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k),
    (emb hij).trans (emb hjk) = emb (hij.trans hjk)
  /-- Compatibility of `simplex` with `emb`. -/
  map_emb : ∀ {i j} (hij : i ≤ j), X.map (emb hij) (simplex j) = simplex i

/-- Extensionality for `SdSimplex` when the dimension profiles agree. -/
theorem SdSimplex.ext' {X : SemiSimplicialSet} {q : ℕ} {τ₁ τ₂ : SdSimplex X q}
    (hdeg : τ₁.deg = τ₂.deg)
    (hsimp : ∀ i, HEq (τ₁.simplex i) (τ₂.simplex i))
    (hemb : ∀ (i j : Fin (q + 1)) (hij : i ≤ j), HEq (τ₁.emb hij) (τ₂.emb hij)) :
    τ₁ = τ₂ := by
  cases τ₁ with
  | mk d₁ sm₁ s₁ e₁ er₁ et₁ m₁ =>
    cases τ₂ with
    | mk d₂ sm₂ s₂ e₂ er₂ et₂ m₂ =>
      dsimp only at hdeg hsimp hemb
      subst hdeg
      have hs : s₁ = s₂ := funext fun i ↦ eq_of_heq (hsimp i)
      have he : @e₁ = @e₂ := by
        funext i j hij
        exact eq_of_heq (hemb i j hij)
      subst hs; subst he
      rfl

/-- Barycentric subdivision `sd X` of a semi-simplicial set `X`. -/
@[expose]
def sd (X : SemiSimplicialSet) : SemiSimplicialSet where
  Simplex q := SdSimplex X q
  map α τ :=
    { deg := fun i ↦ τ.deg (α i)
      strictMono := τ.strictMono.comp α.strictMono
      simplex := fun i ↦ τ.simplex (α i)
      emb := fun hij ↦ τ.emb (α.monotone hij)
      emb_refl := fun i ↦ τ.emb_refl (α i)
      emb_trans := fun hij hjk ↦ τ.emb_trans (α.monotone hij) (α.monotone hjk)
      map_emb := fun hij ↦ τ.map_emb (α.monotone hij) }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Free `G`-action on `sd X` induced by a free `G`-action `aX` on `X`. -/
@[expose]
def sdFreeGAction {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    (aX : FreeGAction G X) : FreeGAction G (sd X) where
  act g τ :=
    { deg := τ.deg
      strictMono := τ.strictMono
      simplex := fun i ↦ aX.act g (τ.simplex i)
      emb := τ.emb
      emb_refl := τ.emb_refl
      emb_trans := τ.emb_trans
      map_emb := fun hij ↦ by rw [← aX.act_map, τ.map_emb hij] }
  act_zero τ := by
    refine SdSimplex.ext' rfl (fun i ↦ heq_of_eq (aX.act_zero _)) (fun _ _ _ ↦ HEq.rfl)
  act_add g h τ := by
    refine SdSimplex.ext' rfl (fun i ↦ heq_of_eq (aX.act_add g h _)) (fun _ _ _ ↦ HEq.rfl)
  act_map _ _ _ := rfl
  act_free {q g τ} h := by
    have h0 : aX.act g (τ.simplex 0) = τ.simplex 0 := by
      have hheq : ∀ (a b : SdSimplex X q), a = b → HEq (a.simplex 0) (b.simplex 0) :=
        fun _ _ heq ↦ by subst heq; rfl
      exact eq_of_heq (hheq _ _ h)
    exact aX.act_free h0

/-- `m`-fold iterated barycentric subdivision `sd^m X`. -/
@[expose]
def sdIter : ℕ → SemiSimplicialSet → SemiSimplicialSet
  | 0, X => X
  | m + 1, X => sd (sdIter m X)

/-- `m`-fold iterated free `G`-action on `sdIter m X`. -/
@[expose]
def sdIterFreeGAction {G : Type*} [AddCommGroup G] :
    ∀ (m : ℕ) {X : SemiSimplicialSet}, FreeGAction G X → FreeGAction G (sdIter m X)
  | 0, _, aX => aX
  | m + 1, _, aX => sdFreeGAction (sdIterFreeGAction m aX)

/-- Dimension bound preservation: if `X` has no simplices above dimension `D`, neither does
`sd X`. -/
theorem sd_dim_le {X : SemiSimplicialSet} {D : ℕ}
    (hD : ∀ q : ℕ, X.Simplex q → q ≤ D) {q : ℕ} (τ : (sd X).Simplex q) : q ≤ D := by
  have h1 : q ≤ τ.deg (Fin.last q) := by
    have hle : ∀ i : Fin (q + 1), i.val ≤ τ.deg i := by
      intro i
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt : τ.deg k.castSucc < τ.deg k.succ := τ.strictMono (Fin.castSucc_lt_succ)
        simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
        omega
    simpa using hle (Fin.last q)
  exact h1.trans (hD _ (τ.simplex (Fin.last q)))

/-- Dimension bound preservation for `sdIter m X`. -/
theorem sdIter_dim_le {X : SemiSimplicialSet} {D : ℕ}
    (hD : ∀ q : ℕ, X.Simplex q → q ≤ D) :
    ∀ (m q : ℕ), (sdIter m X).Simplex q → q ≤ D
  | 0, _, σ => hD _ σ
  | m + 1, _, τ => sd_dim_le (sdIter_dim_le hD m) τ

/-! ### 2. Subdivision Chain Map `subdivChain` and `subdivIterChain` -/

private def prefixSet {q : ℕ} (π : Equiv.Perm (Fin (q + 1))) (i : Fin (q + 1)) :
    Finset (Fin (q + 1)) :=
  Finset.univ.image (fun t : Fin (i.val + 1) ↦ π ⟨t.val, by omega⟩)

private theorem card_prefixSet {q : ℕ} (π : Equiv.Perm (Fin (q + 1))) (i : Fin (q + 1)) :
    (prefixSet π i).card = i.val + 1 := by
  unfold prefixSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have h1 := π.injective hab
    exact Fin.ext (by simpa using congrArg Fin.val h1)

private theorem prefixSet_subset {q : ℕ} (π : Equiv.Perm (Fin (q + 1))) {i j : Fin (q + 1)}
    (hij : i ≤ j) : prefixSet π i ⊆ prefixSet π j := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
  exact Finset.mem_image.mpr ⟨⟨t.val, by omega⟩, Finset.mem_univ _, rfl⟩

private noncomputable def prefixEmb {q : ℕ} (π : Equiv.Perm (Fin (q + 1))) (i : Fin (q + 1)) :
    Fin (i.val + 1) ↪o Fin (q + 1) :=
  (prefixSet π i).orderEmbOfFin (card_prefixSet π i)

private noncomputable def prefixPre {q : ℕ} (π : Equiv.Perm (Fin (q + 1)))
    {i j : Fin (q + 1)} (_hij : i ≤ j) : Finset (Fin (j.val + 1)) :=
  Finset.univ.filter (fun u : Fin (j.val + 1) ↦ prefixEmb π j u ∈ prefixSet π i)

private theorem card_prefixPre {q : ℕ} (π : Equiv.Perm (Fin (q + 1)))
    {i j : Fin (q + 1)} (hij : i ≤ j) : (prefixPre π hij).card = i.val + 1 := by
  have himg : (prefixPre π hij).image (prefixEmb π j) = prefixSet π i := by
    ext x
    simp only [Finset.mem_image, prefixPre, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hx
      have hxj : x ∈ prefixSet π j := prefixSet_subset π hij hx
      have hmem : x ∈ Set.range (prefixEmb π j) := by
        rw [prefixEmb, Finset.range_orderEmbOfFin]; exact hxj
      rcases hmem with ⟨u, rfl⟩
      exact ⟨u, hx, rfl⟩
  rw [← Finset.card_image_of_injective (prefixPre π hij) (prefixEmb π j).injective, himg,
    card_prefixSet]

private noncomputable def prefixRelEmb {q : ℕ} (π : Equiv.Perm (Fin (q + 1)))
    {i j : Fin (q + 1)} (hij : i ≤ j) : Fin (i.val + 1) ↪o Fin (j.val + 1) :=
  (prefixPre π hij).orderEmbOfFin (card_prefixPre π hij)

private theorem prefixRelEmb_trans_prefixEmb {q : ℕ} (π : Equiv.Perm (Fin (q + 1)))
    {i j : Fin (q + 1)} (hij : i ≤ j) :
    (prefixRelEmb π hij).trans (prefixEmb π j) = prefixEmb π i := by
  apply Finset.orderEmbOfFin_unique' (card_prefixSet π i)
  intro t
  have hmem := Finset.orderEmbOfFin_mem (prefixPre π hij) (card_prefixPre π hij) t
  exact (Finset.mem_filter.mp hmem).2

private theorem prefixRelEmb_refl {q : ℕ} (π : Equiv.Perm (Fin (q + 1))) (i : Fin (q + 1)) :
    prefixRelEmb π (le_refl i) = RelEmbedding.refl (· ≤ ·) := by
  apply RelEmbedding.ext
  intro t
  apply (prefixEmb π i).injective
  have h := RelEmbedding.ext_iff.mp (prefixRelEmb_trans_prefixEmb π (le_refl i)) t
  simpa using h

private theorem prefixRelEmb_trans {q : ℕ} (π : Equiv.Perm (Fin (q + 1)))
    {i j k : Fin (q + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    (prefixRelEmb π hij).trans (prefixRelEmb π hjk) = prefixRelEmb π (hij.trans hjk) := by
  apply RelEmbedding.ext
  intro t
  apply (prefixEmb π k).injective
  have h1 := RelEmbedding.ext_iff.mp (prefixRelEmb_trans_prefixEmb π hjk) (prefixRelEmb π hij t)
  have h2 := RelEmbedding.ext_iff.mp (prefixRelEmb_trans_prefixEmb π hij) t
  have h3 := RelEmbedding.ext_iff.mp (prefixRelEmb_trans_prefixEmb π (hij.trans hjk)) t
  simpa using h1.trans (h2.trans h3.symm)

/-- The `q`-simplex of `sd X` indexed by a permutation `π` of the vertices of `σ`. -/
noncomputable def subdivPerm {X : SemiSimplicialSet} {q : ℕ}
    (σ : X.Simplex q) (π : Equiv.Perm (Fin (q + 1))) : (sd X).Simplex q where
  deg i := i.val
  strictMono _ _ h := h
  simplex i := X.map (prefixEmb π i) σ
  emb hij := prefixRelEmb π hij
  emb_refl := prefixRelEmb_refl π
  emb_trans hij hjk := prefixRelEmb_trans π hij hjk
  map_emb hij := by rw [← X.map_comp, prefixRelEmb_trans_prefixEmb]

private theorem sdFreeGAction_subdivPerm {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    (aX : FreeGAction G X) {q : ℕ} (g : G) (σ : X.Simplex q) (π : Equiv.Perm (Fin (q + 1))) :
    (sdFreeGAction aX).act g (subdivPerm σ π) = subdivPerm (aX.act g σ) π := by
  refine SdSimplex.ext' rfl (fun i ↦ heq_of_eq ?_) (fun _ _ _ ↦ HEq.rfl)
  exact aX.act_map g (prefixEmb π i) σ

/-- Subdivision of a single `q`-simplex `σ` as an alternating sum over `Equiv.Perm (Fin (q + 1))`.
-/
noncomputable def subdivCell (X : SemiSimplicialSet) (R : Type*) [CommRing R] {q : ℕ}
    (σ : X.Simplex q) : SChain (sd X) R q :=
  ∑ π : Equiv.Perm (Fin (q + 1)),
    Finsupp.single (subdivPerm σ π : (sd X).Simplex q) (((Equiv.Perm.sign π : ℤ) : R))

private theorem sAug_subdivCell (X : SemiSimplicialSet) (R : Type*) [CommRing R]
    (v : X.Simplex 0) :
    sAug (sd X) R (subdivCell X R v) = 1 := by
  unfold subdivCell
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Equiv.ext fun _ ↦ Subsingleton.elim _ _
  rw [huniv, Finset.sum_singleton, sAug_single]
  simp

private theorem prefixSet_mul_swap_eq {q : ℕ} (π : Equiv.Perm (Fin (q + 2)))
    (k : Fin (q + 1)) (j : Fin (q + 1)) :
    prefixSet (π * Equiv.swap k.castSucc k.succ) (k.castSucc.succAbove j) =
      prefixSet π (k.castSucc.succAbove j) := by
  ext x
  simp only [prefixSet, Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
  have hne : (k.castSucc.succAbove j).val ≠ k.val := by
    intro heq
    exact Fin.succAbove_ne k.castSucc j (Fin.ext heq)
  constructor
  · rintro ⟨t, rfl⟩
    let u : Fin (q + 2) := Equiv.swap k.castSucc k.succ ⟨t.val, by omega⟩
    have hu : u.val < (k.castSucc.succAbove j).val + 1 := by
      dsimp only [u]
      by_cases h1 : (⟨t.val, by omega⟩ : Fin (q + 2)) = k.castSucc
      · rw [h1, Equiv.swap_apply_left]
        have htv : t.val = k.val := congrArg Fin.val h1
        have hlt := t.isLt
        simp only [Fin.val_succ]; omega
      · by_cases h2 : (⟨t.val, by omega⟩ : Fin (q + 2)) = k.succ
        · rw [h2, Equiv.swap_apply_right]
          have htv : t.val = k.val + 1 := congrArg Fin.val h2
          have hlt := t.isLt
          simp only [Fin.val_castSucc]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          exact t.isLt
    exact ⟨⟨u.val, hu⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    let u : Fin (q + 2) := Equiv.swap k.castSucc k.succ ⟨t.val, by omega⟩
    have hu : u.val < (k.castSucc.succAbove j).val + 1 := by
      dsimp only [u]
      by_cases h1 : (⟨t.val, by omega⟩ : Fin (q + 2)) = k.castSucc
      · rw [h1, Equiv.swap_apply_left]
        have htv : t.val = k.val := congrArg Fin.val h1
        have hlt := t.isLt
        simp only [Fin.val_succ]; omega
      · by_cases h2 : (⟨t.val, by omega⟩ : Fin (q + 2)) = k.succ
        · rw [h2, Equiv.swap_apply_right]
          have htv : t.val = k.val + 1 := congrArg Fin.val h2
          have hlt := t.isLt
          simp only [Fin.val_castSucc]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          exact t.isLt
    refine ⟨⟨u.val, hu⟩, ?_⟩
    have hsw : Equiv.swap k.castSucc k.succ ⟨u.val, by omega⟩ = ⟨t.val, by omega⟩ := by
      change Equiv.swap k.castSucc k.succ (Equiv.swap k.castSucc k.succ _) = _
      exact Equiv.swap_apply_self _ _ _
    rw [hsw]

private theorem face_castSucc_subdivPerm_swap {X : SemiSimplicialSet} {q : ℕ}
    (σ : X.Simplex (q + 1)) (π : Equiv.Perm (Fin (q + 2))) (k : Fin (q + 1)) :
    (sd X).face k.castSucc (subdivPerm σ (π * Equiv.swap k.castSucc k.succ)) =
      (sd X).face k.castSucc (subdivPerm σ π) := by
  have hembEq : ∀ j : Fin (q + 1),
      prefixEmb (π * Equiv.swap k.castSucc k.succ) (k.castSucc.succAbove j) =
        prefixEmb π (k.castSucc.succAbove j) := by
    intro j
    have hset := prefixSet_mul_swap_eq π k j
    apply Finset.orderEmbOfFin_unique' (card_prefixSet π (k.castSucc.succAbove j))
    intro t
    rw [← hset]
    exact Finset.orderEmbOfFin_mem _ _ t
  refine SdSimplex.ext' rfl (fun j ↦ heq_of_eq ?_) (fun i j hij ↦ heq_of_eq ?_)
  · change X.map (prefixEmb (π * Equiv.swap k.castSucc k.succ) (k.castSucc.succAbove j)) σ =
      X.map (prefixEmb π (k.castSucc.succAbove j)) σ
    rw [hembEq j]
  · apply RelEmbedding.ext
    intro t
    have hm : k.castSucc.succAbove i ≤ k.castSucc.succAbove j :=
      (Fin.succAboveOrderEmb k.castSucc).monotone hij
    apply (prefixEmb π (k.castSucc.succAbove j)).injective
    have h1 := RelEmbedding.ext_iff.mp
      (prefixRelEmb_trans_prefixEmb (π * Equiv.swap k.castSucc k.succ) hm) t
    have h2 := RelEmbedding.ext_iff.mp (prefixRelEmb_trans_prefixEmb π hm) t
    have h1' : prefixEmb π (k.castSucc.succAbove j)
        (prefixRelEmb (π * Equiv.swap k.castSucc k.succ) hm t) =
        prefixEmb π (k.castSucc.succAbove i) t := by
      have h1a : prefixEmb (π * Equiv.swap k.castSucc k.succ) (k.castSucc.succAbove j)
          (prefixRelEmb (π * Equiv.swap k.castSucc k.succ) hm t) =
          prefixEmb (π * Equiv.swap k.castSucc k.succ) (k.castSucc.succAbove i) t := h1
      rw [hembEq j, hembEq i] at h1a
      exact h1a
    exact h1'.trans h2.symm

private theorem sum_perm_swap_cancel {q : ℕ} {M : Type*} [AddCommGroup M]
    (k : Fin (q + 1)) (f : Equiv.Perm (Fin (q + 2)) → M)
    (hswap : ∀ π, f (π * Equiv.swap k.castSucc k.succ) = -f π) :
    ∑ π : Equiv.Perm (Fin (q + 2)), f π = 0 := by
  classical
  have hne : k.castSucc ≠ k.succ := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    omega
  let sEven := (Finset.univ : Finset (Equiv.Perm (Fin (q + 2)))).filter
    (fun π ↦ Equiv.Perm.sign π = 1)
  let sOdd := (Finset.univ : Finset (Equiv.Perm (Fin (q + 2)))).filter
    (fun π ↦ ¬ Equiv.Perm.sign π = 1)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun π ↦ Equiv.Perm.sign π = 1)]
  have hbij : ∑ π ∈ sOdd, f π = -∑ π ∈ sEven, f π := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun π _ ↦ π * Equiv.swap k.castSucc k.succ) ?_ ?_ ?_ ?_
    · intro π hπ
      have hnot : Equiv.Perm.sign π ≠ 1 := (Finset.mem_filter.mp hπ).2
      have hneg : Equiv.Perm.sign π = -1 := (Int.units_eq_one_or _).resolve_left hnot
      simp only [sEven, Finset.mem_filter, Finset.mem_univ, true_and, map_mul,
        Equiv.Perm.sign_swap hne, hneg]
      decide
    · intro π₁ _ π₂ _ heq
      exact mul_right_cancel heq
    · intro π hπ
      have h1 : Equiv.Perm.sign π = 1 := (Finset.mem_filter.mp hπ).2
      refine ⟨π * Equiv.swap k.castSucc k.succ, ?_, ?_⟩
      · simp only [sOdd, Finset.mem_filter, Finset.mem_univ, true_and, map_mul,
          Equiv.Perm.sign_swap hne, h1]
        decide
      · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    · intro π _
      rw [hswap π, neg_neg]
  change (∑ π ∈ sEven, f π) + (∑ π ∈ sOdd, f π) = 0
  rw [hbij, add_neg_cancel]

private def shiftToLast {q : ℕ} (j : Fin (q + 2)) : Equiv.Perm (Fin (q + 2)) where
  toFun := Fin.lastCases j j.succAbove
  invFun i :=
    if hlt : i.val < j.val then ⟨i.val, by have := j.isLt; omega⟩
    else if heq : i.val = j.val then Fin.last (q + 1)
    else ⟨i.val - 1, by have := i.isLt; omega⟩
  left_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp only [Fin.lastCases_last, lt_irrefl, dite_false, dite_true]
    · intro t
      simp only [Fin.lastCases_castSucc]
      by_cases hlt : t.castSucc < j
      · have h1 : j.succAbove t = t.castSucc := Fin.succAbove_of_castSucc_lt j t hlt
        have hltv : t.val < j.val := by simpa [Fin.lt_def] using hlt
        simp only [h1, Fin.val_castSucc, hltv, dite_true]
        exact Fin.ext rfl
      · have hle : j ≤ t.castSucc := not_lt.mp hlt
        have h1 : j.succAbove t = t.succ := Fin.succAbove_of_le_castSucc j t hle
        have hlev : j.val ≤ t.val := by simpa [Fin.le_def] using hle
        have hnotlt : ¬ (t.succ.val < j.val) := by simp only [Fin.val_succ]; omega
        have hnoteq : ¬ (t.succ.val = j.val) := by simp only [Fin.val_succ]; omega
        simp only [h1, hnotlt, hnoteq, dite_false]
        exact Fin.ext (by simp)
  right_inv i := by
    by_cases hlt : i.val < j.val
    · simp only [hlt, dite_true]
      have hi : (⟨i.val, by have := j.isLt; omega⟩ : Fin (q + 2)) =
          (⟨i.val, by have := j.isLt; omega⟩ : Fin (q + 1)).castSucc := Fin.ext rfl
      rw [hi, Fin.lastCases_castSucc, Fin.succAbove_of_castSucc_lt j _
        (Fin.lt_def.mpr (by simpa using hlt))]
      exact Fin.ext rfl
    · by_cases heq : i.val = j.val
      · simp only [dite_eq_right hlt, dite_eq_left heq, Fin.lastCases_last]
        exact Fin.ext heq.symm
      · simp only [dite_eq_right hlt, dite_eq_right heq]
        have hi : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (q + 2)) =
            (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (q + 1)).castSucc := Fin.ext rfl
        rw [hi, Fin.lastCases_castSucc, Fin.succAbove_of_le_castSucc j _
          (Fin.le_def.mpr (by dsimp; omega))]
        exact Fin.ext (by simp; omega)

private theorem shiftToLast_last {q : ℕ} :
    shiftToLast (Fin.last (q + 1)) = 1 := by
  refine Equiv.ext fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simp [shiftToLast]
  · intro t; simp [shiftToLast, Fin.succAbove_last]

private theorem shiftToLast_castSucc {q : ℕ} (k : Fin (q + 1)) :
    shiftToLast k.castSucc = Equiv.swap k.castSucc k.succ * shiftToLast k.succ := by
  refine Equiv.ext fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simp [shiftToLast]
  · intro t
    simp only [Equiv.Perm.mul_apply, shiftToLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
    by_cases hlt : t < k
    · have hltv : t.val < k.val := Fin.lt_def.mp hlt
      have h1 : k.succ.succAbove t = t.castSucc :=
        Fin.succAbove_of_castSucc_lt k.succ t (Fin.lt_def.mpr (by simp; omega))
      have h2 : k.castSucc.succAbove t = t.castSucc :=
        Fin.succAbove_of_castSucc_lt k.castSucc t (Fin.lt_def.mpr (by simp; omega))
      have hne1 : t.castSucc ≠ k.castSucc := fun h ↦
        (ne_of_lt hlt) (Fin.castSucc_injective _ h)
      have hne2 : t.castSucc ≠ k.succ := fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
      rw [h1, h2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · by_cases heq : t = k
      · subst heq
        have h1 : t.succ.succAbove t = t.castSucc :=
          Fin.succAbove_of_castSucc_lt t.succ t Fin.castSucc_lt_succ
        have h2 : t.castSucc.succAbove t = t.succ :=
          Fin.succAbove_of_le_castSucc t.castSucc t le_rfl
        rw [h1, h2, Equiv.swap_apply_left]
      · have hgt : k < t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hgtv : k.val < t.val := Fin.lt_def.mp hgt
        have h1 : k.succ.succAbove t = t.succ :=
          Fin.succAbove_of_le_castSucc k.succ t (Fin.le_def.mpr (by simp; omega))
        have h2 : k.castSucc.succAbove t = t.succ :=
          Fin.succAbove_of_le_castSucc k.castSucc t (Fin.le_def.mpr (by simp; omega))
        have hne1 : t.succ ≠ k.castSucc := fun h ↦ by
          have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
        have hne2 : t.succ ≠ k.succ := fun h ↦ (ne_of_gt hgt) (Fin.succ_injective _ h)
        rw [h1, h2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private theorem sign_shiftToLast {q : ℕ} (j : Fin (q + 2)) :
    Equiv.Perm.sign (shiftToLast j) = (-1 : ℤˣ) ^ (q + 1 - j.val) := by
  have h : ∀ (d : ℕ) (j : Fin (q + 2)), q + 1 - j.val = d →
      Equiv.Perm.sign (shiftToLast j) = (-1 : ℤˣ) ^ d := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hlast : j = Fin.last (q + 1) := Fin.ext (by have := j.isLt; simp; omega)
      subst hlast
      rw [shiftToLast_last, map_one, pow_zero]
    | succ d ih =>
      intro j hj
      have hlt : j.val < q + 1 := by have := j.isLt; omega
      let k : Fin (q + 1) := ⟨j.val, hlt⟩
      have hjk : j = k.castSucc := Fin.ext rfl
      rw [hjk, shiftToLast_castSucc k, map_mul,
        Equiv.Perm.sign_swap (by intro heq; have := congrArg Fin.val heq; simp at this),
        ih k.succ (by simp [k]; omega), pow_succ']
  exact h (q + 1 - j.val) j rfl

private def extendLast {q : ℕ} (π' : Equiv.Perm (Fin (q + 1))) : Equiv.Perm (Fin (q + 2)) where
  toFun := Fin.lastCases (Fin.last (q + 1)) (fun t ↦ (π' t).castSucc)
  invFun := Fin.lastCases (Fin.last (q + 1)) (fun t ↦ (π'.symm t).castSucc)
  left_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro t; simp
  right_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro t; simp

private theorem extendLast_one {q : ℕ} : extendLast (1 : Equiv.Perm (Fin (q + 1))) = 1 := by
  refine Equiv.ext fun i ↦ ?_; refine Fin.lastCases ?_ ?_ i <;> simp [extendLast]

private theorem extendLast_mul {q : ℕ} (σ τ : Equiv.Perm (Fin (q + 1))) :
    extendLast (σ * τ) = extendLast σ * extendLast τ := by
  refine Equiv.ext fun i ↦ ?_; refine Fin.lastCases ?_ ?_ i <;> simp [extendLast]

private theorem extendLast_swap {q : ℕ} (a b : Fin (q + 1)) :
    extendLast (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
  refine Equiv.ext fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simp only [extendLast, Equiv.coe_fn_mk, Fin.lastCases_last]
    symm
    exact Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm
  · intro t
    simp only [extendLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
    by_cases ha : t = a
    · subst ha; simp
    · by_cases hb : t = b
      · subst hb; simp
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb,
          Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ ha (Fin.castSucc_injective _ h))
            (fun h ↦ hb (Fin.castSucc_injective _ h))]

private theorem sign_extendLast {q : ℕ} (π' : Equiv.Perm (Fin (q + 1))) :
    Equiv.Perm.sign (extendLast π') = Equiv.Perm.sign π' := by
  refine Equiv.Perm.swap_induction_on π' ?_ ?_
  · rw [extendLast_one, map_one, map_one]
  · intro f x y hxy ih
    rw [extendLast_mul, extendLast_swap, map_mul, map_mul, Equiv.Perm.sign_swap hxy,
      Equiv.Perm.sign_swap (fun h ↦ hxy (Fin.castSucc_injective _ h)), ih]

private def insertLast {q : ℕ} (j : Fin (q + 2)) (π' : Equiv.Perm (Fin (q + 1))) :
    Equiv.Perm (Fin (q + 2)) :=
  shiftToLast j * extendLast π'

private theorem insertLast_last {q : ℕ} (j : Fin (q + 2)) (π' : Equiv.Perm (Fin (q + 1))) :
    insertLast j π' (Fin.last (q + 1)) = j := by
  simp [insertLast, extendLast, shiftToLast]

private theorem insertLast_castSucc {q : ℕ} (j : Fin (q + 2)) (π' : Equiv.Perm (Fin (q + 1)))
    (t : Fin (q + 1)) :
    insertLast j π' t.castSucc = j.succAbove (π' t) := by
  simp [insertLast, extendLast, shiftToLast]

private theorem face_last_subdivPerm_insertLast {X : SemiSimplicialSet} {q : ℕ}
    (σ : X.Simplex (q + 1)) (j : Fin (q + 2)) (π' : Equiv.Perm (Fin (q + 1))) :
    (sd X).face (Fin.last (q + 1)) (subdivPerm σ (insertLast j π')) =
      subdivPerm (X.face j σ) π' := by
  have hemb : ∀ i : Fin (q + 1),
      prefixEmb (insertLast j π') i.castSucc =
        (prefixEmb π' i).trans (Fin.succAboveOrderEmb j) := by
    intro i
    symm
    apply Finset.orderEmbOfFin_unique' (card_prefixSet (insertLast j π') i.castSucc)
    intro t
    have hmem : prefixEmb π' i t ∈ prefixSet π' i := Finset.orderEmbOfFin_mem _ _ t
    rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
    rw [RelEmbedding.coe_trans, Function.comp_apply, ← hu]
    refine Finset.mem_image.mpr ⟨⟨u.val, u.isLt⟩, Finset.mem_univ _, ?_⟩
    have hcast : (⟨u.val, by omega⟩ : Fin (q + 2)) = (⟨u.val, by omega⟩ : Fin (q + 1)).castSucc :=
      Fin.ext rfl
    rw [hcast, insertLast_castSucc]
    rfl
  have hdeg : ((sd X).face (Fin.last (q + 1)) (subdivPerm σ (insertLast j π'))).deg =
      (subdivPerm (X.face j σ) π').deg := by
    funext i
    rw [SemiSimplicialSet.face_eq_map]
    simp [sd, subdivPerm, Fin.succAbove_last]
  refine SdSimplex.ext' hdeg (fun i ↦ ?_) (fun a b hab ↦ ?_)
  · have hlast_i : (Fin.last (q + 1)).succAbove i = i.castSucc :=
      congrFun (Fin.succAbove_last (n := q + 1)) i
    have hmap : ∀ (k : Fin (q + 2)) (hk : k = i.castSucc),
        HEq (X.map (prefixEmb (insertLast j π') k) σ) (X.map (prefixEmb π' i) (X.face j σ)) := by
      intro k hk
      subst hk
      refine heq_of_eq ?_
      rw [hemb i, X.map_comp]
      rfl
    exact hmap _ hlast_i
  · have hlast_a : (Fin.last (q + 1)).succAbove a = a.castSucc :=
      congrFun (Fin.succAbove_last (n := q + 1)) a
    have hlast_b : (Fin.last (q + 1)).succAbove b = b.castSucc :=
      congrFun (Fin.succAbove_last (n := q + 1)) b
    have hrel : ∀ (ka kb : Fin (q + 2)) (ha : ka = a.castSucc) (hb : kb = b.castSucc)
        (h : ka ≤ kb),
        HEq (prefixRelEmb (insertLast j π') h) (prefixRelEmb π' hab) := by
      intro ka kb ha hb h
      subst ha; subst hb
      refine heq_of_eq ?_
      apply RelEmbedding.ext
      intro t
      apply (prefixEmb π' b).injective
      apply (Fin.succAboveOrderEmb j).injective
      have h1 := RelEmbedding.ext_iff.mp (prefixRelEmb_trans_prefixEmb (insertLast j π') h) t
      have h2 := RelEmbedding.ext_iff.mp (prefixRelEmb_trans_prefixEmb π' hab) t
      have h1' : prefixEmb (insertLast j π') b.castSucc (prefixRelEmb (insertLast j π') h t) =
          prefixEmb (insertLast j π') a.castSucc t := h1
      rw [hemb b, hemb a, RelEmbedding.coe_trans, RelEmbedding.coe_trans, Function.comp_apply,
        Function.comp_apply] at h1'
      exact h1'.trans (congrArg (Fin.succAboveOrderEmb j) h2.symm)
    exact hrel _ _ hlast_a hlast_b ((Fin.succAboveOrderEmb (Fin.last (q + 1))).monotone hab)

private theorem finset_smul_sum_sd {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a : R) (s : Finset ι) (f : ι → M) :
    a • ∑ i ∈ s, f i = ∑ i ∈ s, a • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, smul_add, ih, Finset.sum_insert hx]

private theorem sBdry_subdivCell (X : SemiSimplicialSet) (R : Type*) [CommRing R] {q : ℕ}
    (σ : X.Simplex (q + 1)) :
    sBdry (sd X) R (subdivCell X R σ) =
      ∑ j : Fin (q + 2), (-1 : R) ^ j.val • subdivCell X R (X.face j σ) := by
  classical
  have hsumB : ∀ {ι : Type} (s : Finset ι) (f : ι → SChain (sd X) R (q + 1)),
      sBdry (sd X) R (∑ i ∈ s, f i) = ∑ i ∈ s, sBdry (sd X) R (f i) := by
    intro ι s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, sBdry_add, ih, Finset.sum_insert ha]
  unfold subdivCell
  rw [hsumB]
  have hcell : ∀ π : Equiv.Perm (Fin (q + 2)),
      sBdry (sd X) R (Finsupp.single (subdivPerm σ π) (((Equiv.Perm.sign π : ℤ) : R))) =
      ∑ r : Fin (q + 2),
        Finsupp.single ((sd X).face r (subdivPerm σ π))
          (((Equiv.Perm.sign π : ℤ) : R) * (-1 : R) ^ r.val) := by
    intro π
    rw [sBdry_single, sBdryCell_eq, finset_smul_sum_sd]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finsupp.smul_single, smul_eq_mul]
  simp_rw [hcell]
  rw [Finset.sum_comm, Fin.sum_univ_castSucc]
  have hcancel : (∑ k : Fin (q + 1), ∑ π : Equiv.Perm (Fin (q + 2)),
      Finsupp.single ((sd X).face k.castSucc (subdivPerm σ π))
        (((Equiv.Perm.sign π : ℤ) : R) * (-1 : R) ^ k.castSucc.val)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    apply sum_perm_swap_cancel k
    intro π
    have hne : k.castSucc ≠ k.succ := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [face_castSucc_subdivPerm_swap, map_mul, Equiv.Perm.sign_swap hne]
    simp only [Units.val_neg, Int.cast_neg, mul_neg, mul_one, neg_mul, Finsupp.single_neg]
  rw [hcancel, zero_add]
  have hbij : (∑ π : Equiv.Perm (Fin (q + 2)),
      Finsupp.single ((sd X).face (Fin.last (q + 1)) (subdivPerm σ π))
        (((Equiv.Perm.sign π : ℤ) : R) * (-1 : R) ^ (Fin.last (q + 1)).val)) =
      ∑ p : Fin (q + 2) × Equiv.Perm (Fin (q + 1)),
        Finsupp.single ((sd X).face (Fin.last (q + 1)) (subdivPerm σ (insertLast p.1 p.2)))
          (((Equiv.Perm.sign (insertLast p.1 p.2) : ℤ) : R) * (-1 : R) ^ (q + 1)) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ insertLast p.1 p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro p₁ _ p₂ _ heq
      have hj : p₁.1 = p₂.1 := by
        have := congrArg (fun f : Equiv.Perm (Fin (q + 2)) ↦ f (Fin.last (q + 1))) heq
        simpa only [insertLast_last] using this
      rcases p₁ with ⟨j₁, π₁⟩
      rcases p₂ with ⟨j₂, π₂⟩
      dsimp only at hj
      subst hj
      congr 1
      refine Equiv.ext fun t ↦ ?_
      have := congrArg (fun f : Equiv.Perm (Fin (q + 2)) ↦ f t.castSucc) heq
      simp only [insertLast_castSucc] at this
      exact Fin.succAbove_right_injective this
    · intro π _
      let j := π (Fin.last (q + 1))
      let ψ : Equiv.Perm (Fin (q + 2)) := (shiftToLast j)⁻¹ * π
      have hψ_last : ψ (Fin.last (q + 1)) = Fin.last (q + 1) := by
        simp only [ψ, Equiv.Perm.mul_apply, j]
        exact (shiftToLast (π (Fin.last (q + 1)))).symm_apply_eq.mpr (by simp [shiftToLast])
      have hψ_lt : ∀ t : Fin (q + 1), (ψ t.castSucc).val < q + 1 := by
        intro t
        have hne : ψ t.castSucc ≠ Fin.last (q + 1) := by
          rw [← hψ_last]
          intro h
          exact Fin.castSucc_ne_last t (ψ.injective h)
        have hlt := (ψ t.castSucc).isLt
        have hne' : (ψ t.castSucc).val ≠ q + 1 := fun hv ↦ hne (Fin.ext hv)
        omega
      have hψ_inv_lt : ∀ t : Fin (q + 1), (ψ.symm t.castSucc).val < q + 1 := by
        intro t
        have hne : ψ.symm t.castSucc ≠ Fin.last (q + 1) := by
          intro h
          have := congrArg ψ h
          rw [ψ.apply_symm_apply, hψ_last] at this
          exact Fin.castSucc_ne_last t this
        have hlt := (ψ.symm t.castSucc).isLt
        have hne' : (ψ.symm t.castSucc).val ≠ q + 1 := fun hv ↦ hne (Fin.ext hv)
        omega
      let π' : Equiv.Perm (Fin (q + 1)) :=
        { toFun := fun t ↦ ⟨(ψ t.castSucc).val, hψ_lt t⟩
          invFun := fun t ↦ ⟨(ψ.symm t.castSucc).val, hψ_inv_lt t⟩
          left_inv := fun t ↦ by
            apply Fin.ext
            change (ψ.symm (ψ t.castSucc)).val = t.val
            rw [ψ.symm_apply_apply]; rfl
          right_inv := fun t ↦ by
            apply Fin.ext
            change (ψ (ψ.symm t.castSucc)).val = t.val
            rw [ψ.apply_symm_apply]; rfl }
      refine ⟨(j, π'), Finset.mem_univ _, ?_⟩
      have hext : extendLast π' = ψ := by
        refine Equiv.ext fun i ↦ ?_
        refine Fin.lastCases ?_ ?_ i
        · simp [extendLast, hψ_last]
        · intro t; apply Fin.ext; simp [extendLast, π']
      rw [insertLast, hext]
      simp [ψ]
  rw [hbij, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [finset_smul_sum_sd]
  apply Finset.sum_congr rfl
  intro π' _
  rw [face_last_subdivPerm_insertLast, Finsupp.smul_single, smul_eq_mul]
  congr 1
  rw [insertLast, map_mul, sign_shiftToLast, sign_extendLast]
  have hcast : ((((-1 : ℤˣ) ^ (q + 1 - j.val) * Equiv.Perm.sign π' : ℤˣ) : ℤ) : R) =
      (-1 : R) ^ (q + 1 - j.val) * (((Equiv.Perm.sign π' : ℤ) : R)) := by
    push_cast
    rfl
  rw [hcast]
  have hpow : (-1 : R) ^ (q + 1 - j.val) * (-1 : R) ^ (q + 1) = (-1 : R) ^ j.val := by
    have hsplit : (q + 1 - j.val) + (q + 1) = 2 * (q + 1 - j.val) + j.val := by
      have := j.isLt; omega
    rw [← pow_add, hsplit, pow_add, pow_mul]
    simp
  calc (-1 : R) ^ (q + 1 - j.val) * ((Equiv.Perm.sign π' : ℤ) : R) * (-1 : R) ^ (q + 1)
      = ((-1 : R) ^ (q + 1 - j.val) * (-1 : R) ^ (q + 1)) * ((Equiv.Perm.sign π' : ℤ) : R) := by
          ring
    _ = (-1 : R) ^ j.val * ((Equiv.Perm.sign π' : ℤ) : R) := by rw [hpow]

private noncomputable def subdivMap (X : SemiSimplicialSet) (R : Type*) [CommRing R] {q : ℕ}
    (c : SChain X R q) : SChain (sd X) R q :=
  c.sum fun σ r ↦ r • subdivCell X R σ

@[simp]
private theorem subdivMap_zero (X : SemiSimplicialSet) (R : Type*) [CommRing R] {q : ℕ} :
    subdivMap X R (0 : SChain X R q) = 0 :=
  Finsupp.sum_zero_index

private theorem subdivMap_add (X : SemiSimplicialSet) (R : Type*) [CommRing R] {q : ℕ}
    (c₁ c₂ : SChain X R q) :
    subdivMap X R (c₁ + c₂) = subdivMap X R c₁ + subdivMap X R c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)

private theorem subdivMap_single (X : SemiSimplicialSet) (R : Type*) [CommRing R] {q : ℕ}
    (σ : X.Simplex q) (r : R) :
    subdivMap X R (Finsupp.single σ r) = r • subdivCell X R σ :=
  Finsupp.sum_single_index (zero_smul R _)

/-- One-step `G`-equivariant barycentric subdivision chain map `C_*(X; R) → C_*(sd X; R)`. -/
noncomputable def subdivChain {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] (aX : FreeGAction G X) :
    EquivChainMap (R := R) aX (sdFreeGAction aX) where
  toFun _ c := subdivMap X R c
  map_zero _ := subdivMap_zero X R
  map_add _ c₁ c₂ := subdivMap_add X R c₁ c₂
  map_smul _ a c := by
    refine Finsupp.induction_linear c ?_ ?_ ?_
    · simp
    · intro c₁ c₂ h₁ h₂
      rw [smul_add, subdivMap_add, subdivMap_add, smul_add, h₁, h₂]
    · intro σ r
      rw [Finsupp.smul_single, smul_eq_mul, subdivMap_single, subdivMap_single, mul_smul]
  map_act q g c := by
    refine Finsupp.induction_linear c ?_ ?_ ?_
    · simp
    · intro c₁ c₂ h₁ h₂
      rw [actSChain_add, subdivMap_add, subdivMap_add, actSChain_add, h₁, h₂]
    · intro σ r
      rw [actSChain_single, subdivMap_single, subdivMap_single, actSChain_smul]
      congr 1
      unfold subdivCell
      have hsumA : ∀ (s : Finset (Equiv.Perm (Fin (q + 1))))
          (f : Equiv.Perm (Fin (q + 1)) → SChain (sd X) R q),
          actSChain (sdFreeGAction aX) g (∑ π ∈ s, f π) =
            ∑ π ∈ s, actSChain (sdFreeGAction aX) g (f π) := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, actSChain_add, ih, Finset.sum_insert ha]
      rw [hsumA]
      apply Finset.sum_congr rfl
      intro π _
      rw [actSChain_single, sdFreeGAction_subdivPerm]
  map_aug c := by
    refine Finsupp.induction_linear c ?_ ?_ ?_
    · simp
    · intro c₁ c₂ h₁ h₂
      rw [subdivMap_add, sAug_add, sAug_add, h₁, h₂]
    · intro v r
      rw [subdivMap_single, sAug_smul, sAug_subdivCell, sAug_single, mul_one]
  map_bdry q c := by
    refine Finsupp.induction_linear c ?_ ?_ ?_
    · simp
    · intro c₁ c₂ h₁ h₂
      rw [subdivMap_add, sBdry_add, sBdry_add, subdivMap_add, h₁, h₂]
    · intro σ r
      rw [subdivMap_single, sBdry_smul, sBdry_subdivCell, sBdry_single, sBdryCell_eq,
        finset_smul_sum_sd]
      have hsumF : ∀ (s : Finset (Fin (q + 2))) (f : Fin (q + 2) → SChain X R q),
          subdivMap X R (∑ j ∈ s, f j) = ∑ j ∈ s, subdivMap X R (f j) := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, subdivMap_add, ih, Finset.sum_insert ha]
      rw [finset_smul_sum_sd, hsumF]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finsupp.smul_single, smul_eq_mul, subdivMap_single, mul_smul]

/-- Identity `EquivChainMap` on `(X, aX)`. -/
def EquivChainMap.id {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] (aX : FreeGAction G X) : EquivChainMap (R := R) aX aX where
  toFun _ c := c
  map_zero _ := rfl
  map_add _ _ _ := rfl
  map_smul _ _ _ := rfl
  map_act _ _ _ := rfl
  map_aug _ := rfl
  map_bdry _ _ := rfl

/-- `m`-fold iterated `G`-equivariant barycentric subdivision chain map
`C_*(X; R) → C_*(sdIter m X; R)`. -/
noncomputable def subdivIterChain {G : Type} [AddCommGroup G] {X : SemiSimplicialSet}
    {R : Type} [CommRing R] (aX : FreeGAction G X) :
    ∀ m : ℕ, EquivChainMap (R := R) aX (sdIterFreeGAction m aX)
  | 0 => EquivChainMap.id aX
  | m + 1 => (subdivChain (sdIterFreeGAction m aX)).comp (subdivIterChain aX m)

/-! ### 3. Iterated Barycentric Coordinates, Face Compatibility, and Mesh Shrinking -/

/-- Push a vector `t : Fin (p + 1) → ℝ` forward along `α : Fin (p + 1) ↪o Fin (q + 1)` by
inserting zeros at coordinates outside `Set.range α`. -/
@[expose]
def pushSimplex {p q : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1)) (t : Fin (p + 1) → ℝ) :
    Fin (q + 1) → ℝ :=
  fun k ↦ ∑ i : Fin (p + 1), if α i = k then t i else 0

/-- Evaluating `pushSimplex α t` at an image coordinate `α i` recovers `t i`. -/
theorem pushSimplex_apply_image {p q : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1))
    (t : Fin (p + 1) → ℝ) (i : Fin (p + 1)) :
    pushSimplex α t (α i) = t i := by
  unfold pushSimplex
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ hne; exact ite_eq_right (fun h ↦ hne (α.injective h))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Evaluating `pushSimplex α t` outside the range of `α` yields `0`. -/
theorem pushSimplex_apply_of_notMem {p q : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1))
    (t : Fin (p + 1) → ℝ) {b : Fin (q + 1)} (hb : ∀ a, α a ≠ b) :
    pushSimplex α t b = 0 := by
  unfold pushSimplex
  exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right (hb a)

/-- `pushSimplex` is additive. -/
theorem pushSimplex_add {p q : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1)) (t₁ t₂ : Fin (p + 1) → ℝ) :
    pushSimplex α (t₁ + t₂) = pushSimplex α t₁ + pushSimplex α t₂ := by
  funext k
  simp only [pushSimplex, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : α i = k <;> simp [h]

/-- `pushSimplex` is scalar-linear. -/
theorem pushSimplex_smul {p q : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1)) (c : ℝ)
    (t : Fin (p + 1) → ℝ) :
    pushSimplex α (fun i ↦ c * t i) = fun k ↦ c * pushSimplex α t k := by
  funext k
  simp only [pushSimplex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : α i = k <;> simp [h]

/-- `pushSimplex` commutes with finite sums. -/
theorem pushSimplex_sum {p q : ℕ} {ι : Type*} (α : Fin (p + 1) ↪o Fin (q + 1))
    (s : Finset ι) (f : ι → Fin (p + 1) → ℝ) (k : Fin (q + 1)) :
    pushSimplex α (fun i ↦ ∑ x ∈ s, f x i) k = ∑ x ∈ s, pushSimplex α (f x) k := by
  simp only [pushSimplex]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : α i = k <;> simp [h]

/-- `pushSimplex` is functorial in the embedding `α`. -/
theorem pushSimplex_comp {p q r : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1))
    (β : Fin (q + 1) ↪o Fin (r + 1)) (t : Fin (p + 1) → ℝ) :
    pushSimplex β (pushSimplex α t) = pushSimplex (α.trans β) t := by
  funext k
  simp only [pushSimplex]
  have h1 : ∀ j : Fin (q + 1),
      (if β j = k then ∑ i : Fin (p + 1), if α i = j then t i else 0 else 0) =
      ∑ i : Fin (p + 1), if β j = k ∧ α i = j then t i else 0 := by
    intro j
    by_cases hj : β j = k
    · rw [ite_eq_left hj]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : α i = j <;> simp [hj, hi]
    · rw [ite_eq_right hj]
      symm
      apply Finset.sum_eq_zero
      intro i _; simp [hj]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (α i)]
  · simp [RelEmbedding.coe_trans]
    rfl
  · intro j _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `pushSimplex` maps `probSimplex (p + 1)` into `probSimplex (q + 1)`. -/
theorem pushSimplex_mem_probSimplex {p q : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1))
    {t : Fin (p + 1) → ℝ} (ht : t ∈ probSimplex (p + 1)) :
    pushSimplex α t ∈ probSimplex (q + 1) := by
  refine ⟨fun k ↦ Finset.sum_nonneg fun i _ ↦ ?_, ?_⟩
  · by_cases h : α i = k
    · rw [ite_eq_left h]; exact ht.1 i
    · rw [ite_eq_right h]
  · simp only [pushSimplex]
    rw [Finset.sum_comm]
    calc ∑ i : Fin (p + 1), ∑ k : Fin (q + 1), (if α i = k then t i else 0)
        = ∑ i : Fin (p + 1), t i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single (α i)]
          · simp
          · intro k _ hne; exact ite_eq_right hne.symm
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = 1 := ht.2

/-- Dimension of the carrier simplex in `X` containing `τ : (sdIter m X).Simplex q`. -/
def carrierDeg {X : SemiSimplicialSet} : ∀ (m : ℕ) {q : ℕ}, (sdIter m X).Simplex q → ℕ
  | 0, q, _ => q
  | m + 1, q, τ => carrierDeg m (τ.simplex (Fin.last q))

/-- Carrier simplex in `X` containing `τ : (sdIter m X).Simplex q`. -/
def carrierSimplex {X : SemiSimplicialSet} :
    ∀ (m : ℕ) {q : ℕ} (τ : (sdIter m X).Simplex q), X.Simplex (carrierDeg m τ)
  | 0, _, σ => σ
  | m + 1, q, τ => carrierSimplex m (τ.simplex (Fin.last q))

/-- Barycentric coordinates of the `i`-th vertex of `τ : (sdIter m X).Simplex q` inside
`carrierSimplex m τ`. -/
noncomputable def vertexCoords {X : SemiSimplicialSet} :
    ∀ (m : ℕ) {q : ℕ} (τ : (sdIter m X).Simplex q),
      Fin (q + 1) → (Fin (carrierDeg m τ + 1) → ℝ)
  | 0, _, _, i => fun k ↦ if k.val = i.val then 1 else 0
  | m + 1, q, τ, i => fun k ↦
      (1 / ((τ.deg i : ℝ) + 1)) *
        ∑ t : Fin (τ.deg i + 1),
          vertexCoords m (τ.simplex (Fin.last q)) (τ.emb (Fin.le_last i) t) k

/-- Every vertex of `sdIter m X` has barycentric coordinates in `probSimplex`. -/
theorem vertexCoords_mem_probSimplex {X : SemiSimplicialSet} :
    ∀ (m : ℕ) {q : ℕ} (τ : (sdIter m X).Simplex q) (i : Fin (q + 1)),
      vertexCoords m τ i ∈ probSimplex (carrierDeg m τ + 1)
  | 0, q, _, i => by
    refine ⟨fun k ↦ by by_cases h : k.val = i.val <;> simp [vertexCoords, h], ?_⟩
    simp only [vertexCoords, carrierDeg]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hne; exact ite_eq_right (fun hv ↦ hne (Fin.ext hv))
    · intro h; exact absurd (Finset.mem_univ i) h
  | m + 1, q, τ, i => by
    let τ' : SdSimplex (sdIter m X) q := τ
    have hpos : (0 : ℝ) < (τ'.deg i : ℝ) + 1 := by positivity
    refine ⟨fun k ↦ ?_, ?_⟩
    · change 0 ≤ (1 / ((τ'.deg i : ℝ) + 1)) *
        ∑ t : Fin (τ'.deg i + 1),
          vertexCoords m (τ'.simplex (Fin.last q)) (τ'.emb (Fin.le_last i) t) k
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ ?_)
      exact (vertexCoords_mem_probSimplex m (τ'.simplex (Fin.last q)) _).1 k
    · change ∑ k : Fin (carrierDeg m (τ'.simplex (Fin.last q)) + 1),
        (1 / ((τ'.deg i : ℝ) + 1)) *
          ∑ t : Fin (τ'.deg i + 1),
            vertexCoords m (τ'.simplex (Fin.last q)) (τ'.emb (Fin.le_last i) t) k = 1
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hsum : ∀ t : Fin (τ'.deg i + 1),
          ∑ k : Fin (carrierDeg m (τ'.simplex (Fin.last q)) + 1),
            vertexCoords m (τ'.simplex (Fin.last q)) (τ'.emb (Fin.le_last i) t) k = 1 :=
        fun t ↦ (vertexCoords_mem_probSimplex m (τ'.simplex (Fin.last q)) _).2
      simp_rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one]
      field_simp

/-- Carrier dimension obeys the dimension bound of `X`. -/
theorem carrierDeg_le {X : SemiSimplicialSet} {D : ℕ}
    (hD : ∀ q : ℕ, X.Simplex q → q ≤ D) :
    ∀ (m : ℕ) {q : ℕ} (τ : (sdIter m X).Simplex q), carrierDeg m τ ≤ D
  | 0, _, σ => hD _ σ
  | m + 1, q, τ => carrierDeg_le hD m (τ.simplex (Fin.last q))

/-- **Mesh shrinking**: in `sdIter m X`, the `ℓ₁` distance between any two vertices of a simplex
shrinks at rate `2 * (D / (D + 1))^m`. -/
theorem vertexCoords_l1_dist_le {X : SemiSimplicialSet} {D : ℕ}
    (hD : ∀ q : ℕ, X.Simplex q → q ≤ D) :
    ∀ (m : ℕ) {q : ℕ} (τ : (sdIter m X).Simplex q) (i j : Fin (q + 1)),
      ∑ k : Fin (carrierDeg m τ + 1), |vertexCoords m τ i k - vertexCoords m τ j k| ≤
        2 * ((D : ℝ) / ((D : ℝ) + 1)) ^ m
  | 0, q, τ, i, j => by
    simp only [pow_zero, mul_one, vertexCoords, carrierDeg]
    calc ∑ k : Fin (q + 1),
            |(if k.val = i.val then (1 : ℝ) else 0) - (if k.val = j.val then (1 : ℝ) else 0)|
        ≤ ∑ k : Fin (q + 1),
            (|if k.val = i.val then (1 : ℝ) else 0| + |if k.val = j.val then (1 : ℝ) else 0|) := by
          refine Finset.sum_le_sum fun k _ ↦ abs_sub _ _
      _ = (∑ k : Fin (q + 1), if k.val = i.val then (1 : ℝ) else 0) +
            (∑ k : Fin (q + 1), if k.val = j.val then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib]
          congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      _ = 2 := by
          have h1 : ∀ u : Fin (q + 1),
              (∑ k : Fin (q + 1), if k.val = u.val then (1 : ℝ) else 0) = 1 := by
            intro u
            rw [Finset.sum_eq_single u]
            · simp
            · intro k _ hne; exact ite_eq_right (fun hv ↦ hne (Fin.ext hv))
            · intro h; exact absurd (Finset.mem_univ u) h
          rw [h1 i, h1 j]
          norm_num
  | m + 1, q, τ, i, j => by
    suffices hle : ∀ (i j : Fin (q + 1)), i ≤ j →
        ∑ k : Fin (carrierDeg (m + 1) τ + 1),
          |vertexCoords (m + 1) τ i k - vertexCoords (m + 1) τ j k| ≤
        2 * ((D : ℝ) / ((D : ℝ) + 1)) ^ (m + 1) by
      rcases le_total i j with hij | hji
      · exact hle i j hij
      · simpa only [abs_sub_comm] using hle j i hji
    intro i j hij
    let top := τ.simplex (Fin.last q)
    let M : ℝ := 2 * ((D : ℝ) / ((D : ℝ) + 1)) ^ m
    have hM : ∀ u v : Fin (τ.deg (Fin.last q) + 1),
        ∑ k : Fin (carrierDeg m top + 1),
          |vertexCoords m top u k - vertexCoords m top v k| ≤ M :=
      fun u v ↦ vertexCoords_l1_dist_le hD m top u v
    have hM_nonneg : 0 ≤ M := by positivity
    let eᵢⱼ : Fin (τ.deg i + 1) ↪o Fin (τ.deg j + 1) := τ.emb hij
    let eⱼ : Fin (τ.deg j + 1) ↪o Fin (τ.deg (Fin.last q) + 1) := τ.emb (Fin.le_last j)
    let A : Finset (Fin (τ.deg j + 1)) := Finset.univ.image eᵢⱼ
    have hcardA : A.card = τ.deg i + 1 := by
      rw [Finset.card_image_of_injective _ eᵢⱼ.injective, Finset.card_univ, Fintype.card_fin]
    have ha_le_b : τ.deg i ≤ τ.deg j := τ.strictMono.monotone hij
    have hb_le_D : τ.deg j ≤ D := by
      have h1 : τ.deg j ≤ τ.deg (Fin.last q) := τ.strictMono.monotone (Fin.le_last j)
      have h2 : τ.deg (Fin.last q) ≤ D := sdIter_dim_le hD m _ top
      omega
    have hcardAc : Aᶜ.card = τ.deg j - τ.deg i := by
      rw [Finset.card_compl, Fintype.card_fin, hcardA]
      omega
    have hbarA_eq : ∀ k : Fin (carrierDeg m top + 1),
        vertexCoords (m + 1) τ i k =
          (1 / ((τ.deg i : ℝ) + 1)) * ∑ x ∈ A, vertexCoords m top (eⱼ x) k := by
      intro k
      simp only [vertexCoords]
      congr 1
      rw [Finset.sum_image (fun x _ y _ h ↦ eᵢⱼ.injective h)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hcomp := RelEmbedding.ext_iff.mp (τ.emb_trans hij (Fin.le_last j)) t
      exact congrArg (fun u ↦ vertexCoords m top u k) hcomp.symm
    have hdiff_eq : ∀ k : Fin (carrierDeg m top + 1),
        vertexCoords (m + 1) τ i k - vertexCoords (m + 1) τ j k =
          (1 / ((τ.deg j : ℝ) + 1)) *
            ∑ y ∈ Aᶜ, (vertexCoords (m + 1) τ i k - vertexCoords m top (eⱼ y) k) := by
      intro k
      have hsplit : ∑ y : Fin (τ.deg j + 1), vertexCoords m top (eⱼ y) k =
          (∑ y ∈ A, vertexCoords m top (eⱼ y) k) + ∑ y ∈ Aᶜ, vertexCoords m top (eⱼ y) k :=
        (Finset.sum_add_sum_compl A _).symm
      have hA_sum : ∑ y ∈ A, vertexCoords m top (eⱼ y) k =
          ((τ.deg i : ℝ) + 1) * vertexCoords (m + 1) τ i k := by
        rw [hbarA_eq k]
        have ha_pos : (τ.deg i : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      have hAc_const : ∑ _ ∈ Aᶜ, vertexCoords (m + 1) τ i k =
          (((τ.deg j : ℝ) + 1) - ((τ.deg i : ℝ) + 1)) * vertexCoords (m + 1) τ i k := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardAc, Nat.cast_sub ha_le_b]
        ring
      have hb_pos : (τ.deg j : ℝ) + 1 ≠ 0 := by positivity
      rw [Finset.sum_sub_distrib, hAc_const]
      change vertexCoords (m + 1) τ i k -
        (1 / ((τ.deg j : ℝ) + 1)) * (∑ y : Fin (τ.deg j + 1), vertexCoords m top (eⱼ y) k) = _
      rw [hsplit, hA_sum]
      field_simp
      ring
    have hpt_bound : ∀ y : Fin (τ.deg j + 1),
        ∑ k : Fin (carrierDeg m top + 1),
          |vertexCoords (m + 1) τ i k - vertexCoords m top (eⱼ y) k| ≤ M := by
      intro y
      have ha_pos : (0 : ℝ) < (τ.deg i : ℝ) + 1 := by positivity
      have hterm : ∀ k : Fin (carrierDeg m top + 1),
          |vertexCoords (m + 1) τ i k - vertexCoords m top (eⱼ y) k| ≤
            (1 / ((τ.deg i : ℝ) + 1)) *
              ∑ x ∈ A, |vertexCoords m top (eⱼ x) k - vertexCoords m top (eⱼ y) k| := by
        intro k
        have heq : vertexCoords (m + 1) τ i k - vertexCoords m top (eⱼ y) k =
            (1 / ((τ.deg i : ℝ) + 1)) *
              ∑ x ∈ A, (vertexCoords m top (eⱼ x) k - vertexCoords m top (eⱼ y) k) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, hcardA, nsmul_eq_mul, hbarA_eq k,
            Nat.cast_add, Nat.cast_one]
          field_simp
        rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((τ.deg i : ℝ) + 1))]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      calc ∑ k : Fin (carrierDeg m top + 1),
              |vertexCoords (m + 1) τ i k - vertexCoords m top (eⱼ y) k|
          ≤ ∑ k : Fin (carrierDeg m top + 1),
              (1 / ((τ.deg i : ℝ) + 1)) *
                ∑ x ∈ A, |vertexCoords m top (eⱼ x) k - vertexCoords m top (eⱼ y) k| :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (1 / ((τ.deg i : ℝ) + 1)) *
              ∑ x ∈ A, ∑ k : Fin (carrierDeg m top + 1),
                |vertexCoords m top (eⱼ x) k - vertexCoords m top (eⱼ y) k| := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (1 / ((τ.deg i : ℝ) + 1)) * ∑ _ ∈ A, M := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum fun x _ ↦ hM (eⱼ x) (eⱼ y)
        _ = M := by
            rw [Finset.sum_const, hcardA, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            field_simp
    have hratio : ((τ.deg j - τ.deg i : ℕ) : ℝ) / ((τ.deg j : ℝ) + 1) ≤
        (D : ℝ) / ((D : ℝ) + 1) := by
      have hb_pos : (0 : ℝ) < (τ.deg j : ℝ) + 1 := by positivity
      have hD_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ hb_pos hD_pos, Nat.cast_sub ha_le_b]
      have ha_nn : (0 : ℝ) ≤ (τ.deg i : ℝ) := Nat.cast_nonneg _
      have hb_le : (τ.deg j : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hb_le_D
      nlinarith
    calc ∑ k : Fin (carrierDeg (m + 1) τ + 1),
            |vertexCoords (m + 1) τ i k - vertexCoords (m + 1) τ j k|
        ≤ ∑ k : Fin (carrierDeg m top + 1),
            (1 / ((τ.deg j : ℝ) + 1)) *
              ∑ y ∈ Aᶜ, |vertexCoords (m + 1) τ i k - vertexCoords m top (eⱼ y) k| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [hdiff_eq k, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((τ.deg j : ℝ) + 1))]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = (1 / ((τ.deg j : ℝ) + 1)) *
            ∑ y ∈ Aᶜ, ∑ k : Fin (carrierDeg m top + 1),
              |vertexCoords (m + 1) τ i k - vertexCoords m top (eⱼ y) k| := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (1 / ((τ.deg j : ℝ) + 1)) * ∑ _ ∈ Aᶜ, M := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun y _ ↦ hpt_bound y
      _ = (((τ.deg j - τ.deg i : ℕ) : ℝ) / ((τ.deg j : ℝ) + 1)) * M := by
          rw [Finset.sum_const, hcardAc, nsmul_eq_mul]; ring
      _ ≤ ((D : ℝ) / ((D : ℝ) + 1)) * M := mul_le_mul_of_nonneg_right hratio hM_nonneg
      _ = 2 * ((D : ℝ) / ((D : ℝ) + 1)) ^ (m + 1) := by dsimp only [M]; rw [pow_succ]; ring

/-- Face compatibility of iterated barycentric coordinates: mapping `τ` by `α` corresponds to
a face embedding `β` of carrier simplices whose `pushSimplex β` matches `vertexCoords`. -/
theorem carrier_map_compat {X : SemiSimplicialSet} :
    ∀ (m : ℕ) {p q : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1)) (τ : (sdIter m X).Simplex q),
      ∃ β : Fin (carrierDeg m ((sdIter m X).map α τ) + 1) ↪o Fin (carrierDeg m τ + 1),
        carrierSimplex m ((sdIter m X).map α τ) = X.map β (carrierSimplex m τ) ∧
        ∀ i : Fin (p + 1),
          vertexCoords m τ (α i) =
            pushSimplex β (vertexCoords m ((sdIter m X).map α τ) i)
  | 0, p, q, α, σ => by
    refine ⟨α, rfl, fun i ↦ ?_⟩
    funext k
    change Fin (q + 1) at k
    change (if k.val = (α i).val then (1 : ℝ) else 0) =
      ∑ j : Fin (p + 1), if α j = k then if j.val = i.val then (1 : ℝ) else 0 else 0
    rw [Finset.sum_eq_single i]
    · by_cases h : k.val = (α i).val
      · have h' : α i = k := Fin.ext h.symm
        simp [h, h']
      · have h' : α i ≠ k := fun heq ↦ h (congrArg Fin.val heq.symm)
        simp [h, h']
    · intro j _ hne
      by_cases hj : α j = k
      · simp [hj, show j.val ≠ i.val from fun hv ↦ hne (Fin.ext hv)]
      · simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  | m + 1, p, q, α, τ => by
    let τ' : SdSimplex (sdIter m X) q := τ
    let α' : Fin (τ'.deg (α (Fin.last p)) + 1) ↪o Fin (τ'.deg (Fin.last q) + 1) :=
      τ'.emb (Fin.le_last (α (Fin.last p)))
    let τα : SdSimplex (sdIter m X) p := (sd (sdIter m X)).map α τ
    have htop : τα.simplex (Fin.last p) = (sdIter m X).map α' (τ'.simplex (Fin.last q)) :=
      (τ'.map_emb (Fin.le_last (α (Fin.last p)))).symm
    obtain ⟨β₀, hβ₀_simp, hβ₀_coord⟩ := carrier_map_compat m α' (τ'.simplex (Fin.last q))
    have hdegEq : carrierDeg m (τα.simplex (Fin.last p)) =
        carrierDeg m ((sdIter m X).map α' (τ'.simplex (Fin.last q))) :=
      congrArg (carrierDeg m) htop
    let β : Fin (carrierDeg m (τα.simplex (Fin.last p)) + 1) ↪o
        Fin (carrierDeg m (τ'.simplex (Fin.last q)) + 1) :=
      (eqEmb hdegEq).trans β₀
    refine ⟨β, ?_, ?_⟩
    · have hsimpEq : ∀ {s₁ s₂ : (sdIter m X).Simplex (τ'.deg (α (Fin.last p)))}
          (hs : s₁ = s₂),
          carrierSimplex m s₁ =
            X.map (eqEmb (congrArg (carrierDeg m) hs)) (carrierSimplex m s₂) := by
        intro s₁ s₂ hs
        subst hs
        have hrefl : eqEmb (rfl : carrierDeg m s₁ = carrierDeg m s₁) =
            RelEmbedding.refl (· ≤ ·) := RelEmbedding.ext fun _ ↦ Fin.ext rfl
        rw [hrefl, X.map_id]
      change carrierSimplex m (τα.simplex (Fin.last p)) =
        X.map ((eqEmb hdegEq).trans β₀) (carrierSimplex m (τ'.simplex (Fin.last q)))
      rw [X.map_comp, ← hβ₀_simp]
      exact hsimpEq htop
    · intro i
      funext k
      change Fin (carrierDeg m (τ'.simplex (Fin.last q)) + 1) at k
      have hcoordEq : ∀ {s₁ s₂ : (sdIter m X).Simplex (τ'.deg (α (Fin.last p)))}
          (hs : s₁ = s₂) (u : Fin (τ'.deg (α (Fin.last p)) + 1)),
          pushSimplex (eqEmb (congrArg (carrierDeg m) hs)) (vertexCoords m s₁ u) =
            vertexCoords m s₂ u := by
        intro s₁ s₂ hs u
        subst hs
        funext r
        simp only [pushSimplex]
        rw [Finset.sum_eq_single r]
        · have heq : eqEmb rfl r = r := Fin.ext rfl
          rw [ite_eq_left heq]
        · intro x _ hne
          have hne' : eqEmb rfl x ≠ r := fun h ↦ hne (Fin.ext (congrArg Fin.val h))
          exact ite_eq_right hne'
        · intro h; exact absurd (Finset.mem_univ r) h
      have hstep : ∀ t : Fin (τ'.deg (α i) + 1),
          vertexCoords m (τ'.simplex (Fin.last q)) (τ'.emb (Fin.le_last (α i)) t) k =
          pushSimplex β
            (vertexCoords m (τα.simplex (Fin.last p))
              (τ'.emb (α.monotone (Fin.le_last i)) t)) k := by
        intro t
        have hcomp := RelEmbedding.ext_iff.mp
          (τ'.emb_trans (α.monotone (Fin.le_last i)) (Fin.le_last (α (Fin.last p)))) t
        have h1 : τ'.emb (Fin.le_last (α i)) t = α' (τ'.emb (α.monotone (Fin.le_last i)) t) :=
          hcomp.symm
        rw [h1, hβ₀_coord, ← hcoordEq htop, pushSimplex_comp]
        rfl
      change (1 / ((τ'.deg (α i) : ℝ) + 1)) *
          ∑ t : Fin (τ'.deg (α i) + 1),
            vertexCoords m (τ'.simplex (Fin.last q)) (τ'.emb (Fin.le_last (α i)) t) k =
        pushSimplex β (fun r ↦ (1 / ((τ'.deg (α i) : ℝ) + 1)) *
          ∑ t : Fin (τ'.deg (α i) + 1),
            vertexCoords m (τα.simplex (Fin.last p))
              (τ'.emb (α.monotone (Fin.le_last i)) t) r) k
      have hsm := congrFun (pushSimplex_smul β (1 / ((τ'.deg (α i) : ℝ) + 1))
        (fun r ↦ ∑ t : Fin (τ'.deg (α i) + 1),
          vertexCoords m (τα.simplex (Fin.last p))
            (τ'.emb (α.monotone (Fin.le_last i)) t) r)) k
      rw [hsm, pushSimplex_sum]
      congr 1
      exact Finset.sum_congr rfl fun t _ ↦ hstep t

/-- `G`-equivariance of `carrierDeg`, `carrierSimplex`, and `vertexCoords`: the group action leaves
barycentric coordinates untouched and translates the carrier simplex by `g`. -/
theorem carrier_act {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet} (aX : FreeGAction G X) :
    ∀ (m : ℕ) {q : ℕ} (g : G) (τ : (sdIter m X).Simplex q),
      ∃ _ : carrierDeg m ((sdIterFreeGAction m aX).act g τ) = carrierDeg m τ,
        HEq (carrierSimplex m ((sdIterFreeGAction m aX).act g τ)) (aX.act g (carrierSimplex m τ)) ∧
        ∀ i : Fin (q + 1), HEq (vertexCoords m ((sdIterFreeGAction m aX).act g τ) i)
          (vertexCoords m τ i)
  | 0, _, _, _ => ⟨rfl, HEq.rfl, fun _ ↦ HEq.rfl⟩
  | m + 1, q, g, τ => by
    let τ' : SdSimplex (sdIter m X) q := τ
    obtain ⟨h, hs, hc⟩ := carrier_act aX m g (τ'.simplex (Fin.last q))
    refine ⟨h, hs, fun i ↦ ?_⟩
    have hfn : ∀ {a b : ℕ} (hab : a = b) (f₁ : Fin (a + 1) → ℝ) (f₂ : Fin (b + 1) → ℝ),
        (∀ k : Fin (a + 1), f₁ k = f₂ ⟨k.val, by omega⟩) → HEq f₁ f₂ := by
      intro a b hab f₁ f₂ hpt
      subst hab
      exact heq_of_eq (funext hpt)
    refine hfn h _ _ fun k ↦ ?_
    change (1 / ((τ'.deg i : ℝ) + 1)) *
        ∑ t : Fin (τ'.deg i + 1),
          vertexCoords m ((sdIterFreeGAction m aX).act g (τ'.simplex (Fin.last q)))
            (τ'.emb (Fin.le_last i) t) k =
      (1 / ((τ'.deg i : ℝ) + 1)) *
        ∑ t : Fin (τ'.deg i + 1),
          vertexCoords m (τ'.simplex (Fin.last q)) (τ'.emb (Fin.le_last i) t) ⟨k.val, by omega⟩
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hct := hc (τ'.emb (Fin.le_last i) t)
    have hval : ∀ {a b : ℕ} (hab : a = b) {u : Fin (a + 1) → ℝ} {v : Fin (b + 1) → ℝ},
        HEq u v → ∀ k : Fin (a + 1), u k = v ⟨k.val, by omega⟩ := by
      intro a b hab u v huv k; subst hab; subst huv; rfl
    exact hval h hct k

/-- Evaluating any face-compatible function on the `i`-th `0`-simplex of `τ` agrees with evaluating
it on `(carrierSimplex m τ, vertexCoords m τ i)`. -/
theorem eval_faceCompat_vertex {X : SemiSimplicialSet} {E : Type*}
    (F : ∀ q : ℕ, X.Simplex q → (Fin (q + 1) → ℝ) → E)
    (hcompat : ∀ {p q : ℕ} (α : Fin (p + 1) ↪o Fin (q + 1)) (σ : X.Simplex q)
      (t : Fin (p + 1) → ℝ), t ∈ probSimplex (p + 1) →
      F p (X.map α σ) t = F q σ (pushSimplex α t))
    (m : ℕ) {q : ℕ} (τ : (sdIter m X).Simplex q) (i : Fin (q + 1)) :
    let v := (sdIter m X).map (vertexEmb i) τ
    F (carrierDeg m v) (carrierSimplex m v) (vertexCoords m v 0) =
      F (carrierDeg m τ) (carrierSimplex m τ) (vertexCoords m τ i) := by
  intro v
  obtain ⟨β, hβ_simp, hβ_coord⟩ := carrier_map_compat m (vertexEmb i) τ
  have h1 : vertexCoords m τ i = pushSimplex β (vertexCoords m v 0) := hβ_coord 0
  rw [hβ_simp, h1]
  exact hcompat β (carrierSimplex m τ) (vertexCoords m v 0) (vertexCoords_mem_probSimplex m v 0)

/-- Evaluating any face-compatible function on `act g τ` translates the carrier simplex by `g`
without altering `vertexCoords`. -/
theorem eval_faceCompat_act {G : Type*} [AddCommGroup G] {X : SemiSimplicialSet}
    (aX : FreeGAction G X) {E : Type*}
    (F : ∀ q : ℕ, X.Simplex q → (Fin (q + 1) → ℝ) → E)
    (m : ℕ) {q : ℕ} (g : G) (τ : (sdIter m X).Simplex q) (i : Fin (q + 1)) :
    let τ' := (sdIterFreeGAction m aX).act g τ
    F (carrierDeg m τ') (carrierSimplex m τ') (vertexCoords m τ' i) =
      F (carrierDeg m τ) (aX.act g (carrierSimplex m τ)) (vertexCoords m τ i) := by
  intro τ'
  obtain ⟨h, hs, hc⟩ := carrier_act aX m g τ
  have hcong : ∀ {a b : ℕ} (hab : a = b) {σ₁ : X.Simplex a} {σ₂ : X.Simplex b}
      {t₁ : Fin (a + 1) → ℝ} {t₂ : Fin (b + 1) → ℝ},
      HEq σ₁ σ₂ → HEq t₁ t₂ → F a σ₁ t₁ = F b σ₂ t₂ := by
    intro a b hab σ₁ σ₂ t₁ t₂ hσ ht; subst hab; subst hσ; subst ht; rfl
  exact hcong h hs (hc i)

end Papers.arxiv_2509_16802
