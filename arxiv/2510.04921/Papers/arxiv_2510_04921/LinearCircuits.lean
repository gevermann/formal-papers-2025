module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Cleve, Zhiqian Ding, Luke
   Schaeffer, "Improved Clifford operations in constant commutative depth", arXiv:2510.04921,
   https://arxiv.org/abs/2510.04921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04921.Thompson
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Constant-Commutative-Depth Circuits for Arbitrary Linear Operations

This module formalizes Section 4.1 of Cleve, Ding, and Schaeffer (`arXiv:2510.04921`):

* Lemma `lem:invertible_upper_block_2` (`lem_invertible_upper_block`,
  `lem_invertible_upper_block_lt`): making the principal `m × m` submatrix invertible via one
  lower block addition layer.
* Lemma `lem:schur` (`lem_schur`, `lem_schur_zmod2`): Schur complement block factorization.
* Theorem `thm:ten_layers` (`thm_ten_layers`): every `2m × 2m` invertible binary matrix (`m ≥ 3`)
  with invertible top-left `m × m` block has a CNOT circuit of commutative depth `10` and zero
  ancillas (Eq. `fig:p2`).
* Corollary `cor:main_linear` (`cor_main_linear`): every `2m × 2m` invertible binary matrix
  (for all `m : ℕ`) has a CNOT circuit of commutative depth `11` and zero ancillas.
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix Finset Cslib.Quantum

/-! ### Lemma `lem:invertible_upper_block_2`: making the top-left block invertible -/

/-- Over `ZMod 2`, a square matrix with linearly independent columns is invertible (`det = 1`). -/
private theorem isUnit_det_of_linearIndependent_cols {m : ℕ}
    (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (hli : LinearIndependent (ZMod 2) (fun j : Fin m => fun i => A i j)) :
    IsUnit A.det := by
  have hinj : Function.Injective (Matrix.toLin' A) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hcomb : ∑ j : Fin m, v j • (fun i => A i j) = 0 := by
      funext i
      have hi := congrFun hv i
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
    funext j
    exact Fintype.linearIndependent_iff.mp hli v hcomb j
  have hbij : Function.Bijective (Matrix.toLin' A) := Finite.injective_iff_bijective.mp hinj
  let e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) := LinearEquiv.ofBijective _ hbij
  let B : Matrix (Fin m) (Fin m) (ZMod 2) := LinearMap.toMatrix' e.symm.toLinearMap
  have hAB : A * B = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext; intro v
    rw [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_toMatrix']
    exact e.apply_symm_apply v
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨B.det, hdet⟩

/-- Helper: adding a vector outside the span of a linearly independent finite set preserves
linear independence. -/
private theorem linearIndependent_insert_finset {α : Type*} [DecidableEq α] {m : ℕ}
    (f : α → (Fin m → ZMod 2)) (S : Finset α) (x : α) (hx : x ∉ S)
    (hS : LinearIndependent (ZMod 2) (fun s : S => f s.val))
    (hnot : f x ∉ Submodule.span (ZMod 2) (Set.range fun s : S => f s.val)) :
    LinearIndependent (ZMod 2) (fun s : (insert x S : Finset α) => f s.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let xS : (insert x S : Finset α) := ⟨x, Finset.mem_insert_self x S⟩
  have hsplit : ∑ s : (insert x S : Finset α), c s • f s.val =
      c xS • f x + ∑ s : S, c ⟨s.val, Finset.mem_insert_of_mem s.property⟩ • f s.val := by
    have h1 : (Finset.univ : Finset (insert x S : Finset α)) =
        insert xS (Finset.univ.erase xS) := (Finset.insert_erase (Finset.mem_univ xS)).symm
    rw [h1, Finset.sum_insert (Finset.notMem_erase xS _)]
    congr 1
    refine Finset.sum_bij (fun (s : (insert x S : Finset α)) hs =>
      (⟨s.val, by
        have hne : s ≠ xS := (Finset.mem_erase.mp hs).1
        have hne' : s.val ≠ x := fun h => hne (Subtype.ext h)
        exact (Finset.mem_insert.mp s.property).resolve_left hne'⟩ : S)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Subtype.ext (congrArg (fun z : S => z.val) h)
    · intro b _
      refine ⟨⟨b.val, Finset.mem_insert_of_mem b.property⟩,
        Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
      intro h
      have hval : b.val = x := congrArg Subtype.val h
      exact hx (hval ▸ b.property)
    · intro _ _; rfl
  rw [hsplit] at hc
  have hcx : c xS = 0 := by
    rcases zmod2_eq_zero_or_one (c xS) with h0 | h1
    · exact h0
    · exfalso; apply hnot
      rw [h1, one_smul] at hc
      have hfx : f x = ∑ s : S, c ⟨s.val, Finset.mem_insert_of_mem s.property⟩ • f s.val := by
        funext i
        have hi := congrFun hc i
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        calc f x i = f x i + (∑ s : S, c ⟨s.val, Finset.mem_insert_of_mem s.property⟩ • f s.val) i +
              (∑ s : S, c ⟨s.val, Finset.mem_insert_of_mem s.property⟩ • f s.val) i := by
              rw [add_assoc, zmod2_add_self, add_zero]
          _ = (∑ s : S, c ⟨s.val, Finset.mem_insert_of_mem s.property⟩ • f s.val) i := by
              rw [hi, zero_add]
      rw [hfx]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  rw [hcx, zero_smul, zero_add] at hc
  have hcs := Fintype.linearIndependent_iff.mp hS _ hc
  intro s
  by_cases hs : s = xS
  · subst hs; exact hcx
  · have hs_mem : s.val ∈ S :=
      (Finset.mem_insert.mp s.property).resolve_left (fun h => hs (Subtype.ext h))
    exact hcs ⟨s.val, hs_mem⟩

/-- **Lemma (`lem:invertible_upper_block_2`)**: for any invertible `(m + k) × (m + k)` binary block
matrix `M = [[A', B'], [C', D']]`, there exists a `k × m` binary matrix `X` such that
`M * [[I, 0], [X, I]] = [[A' + B' * X, B'], [C' + D' * X, D']]` has invertible top-left block
`A' + B' * X`. -/
theorem lem_invertible_upper_block {m k : ℕ}
    (A' : Matrix (Fin m) (Fin m) (ZMod 2)) (B' : Matrix (Fin m) (Fin k) (ZMod 2))
    (C' : Matrix (Fin k) (Fin m) (ZMod 2)) (D' : Matrix (Fin k) (Fin k) (ZMod 2))
    (hM : IsUnit (fromBlocksFin' A' B' C' D').det) :
    ∃ X : Matrix (Fin k) (Fin m) (ZMod 2),
      IsUnit (A' + B' * X).det ∧
      fromBlocksFin' A' B' C' D' * fromBlocksFin' 1 0 X 1 =
        fromBlocksFin' (A' + B' * X) B' (C' + D' * X) D' := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let col : Fin m ⊕ Fin k → (Fin m → ZMod 2) := fun s i =>
    match s with
    | Sum.inl j => A' i j
    | Sum.inr l => B' i l
  -- The columns of `[A' B']` span `Fin m → ZMod 2` because `M` is invertible.
  have hcol_span : Submodule.span (ZMod 2) (Set.range col) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let Mgl : GL (Fin (m + k)) (ZMod 2) := ((Matrix.isUnit_iff_isUnit_det _).mpr hM).unit
    let w : Fin (m + k) → ZMod 2 := fun r =>
      match finSumFinEquiv.symm r with
      | Sum.inl i => v i
      | Sum.inr _ => 0
    let u : Fin (m + k) → ZMod 2 := Mgl.inv *ᵥ w
    have hMu : fromBlocksFin' A' B' C' D' *ᵥ u = w := by
      change Mgl.val *ᵥ (Mgl.inv *ᵥ w) = w
      rw [Matrix.mulVec_mulVec, Mgl.val_inv, Matrix.one_mulVec]
    have hv_eq : v = ∑ s : Fin m ⊕ Fin k, u (finSumFinEquiv s) • col s := by
      funext i
      have hi := congrFun hMu (finSumFinEquiv (Sum.inl i))
      simp only [w, Equiv.symm_apply_apply] at hi
      rw [← hi, Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [fromBlocksFin'_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm]
      cases s <;> simp [col]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  -- Pick a maximal linearly independent subset `S₀` of the columns of `A'`.
  let indA : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun S => LinearIndependent (ZMod 2) (fun j : S => col (Sum.inl j.val))
  have hA_ne : indA.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Fintype.linearIndependent_iff]; intro _ _ j; exact absurd j.property (Finset.notMem_empty _)
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := Finset.exists_max_image indA Finset.card hA_ne
  have hS₀_li : LinearIndependent (ZMod 2) (fun j : S₀ => col (Sum.inl j.val)) :=
    (Finset.mem_filter.mp hS₀_mem).2
  have hS₀_spanA : ∀ j : Fin m,
      col (Sum.inl j) ∈ Submodule.span (ZMod 2) (Set.range fun s : S₀ => col (Sum.inl s.val)) := by
    intro j
    by_cases hj : j ∈ S₀
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · by_contra hnot
      have hli' := linearIndependent_insert_finset (fun t : Fin m => col (Sum.inl t)) S₀ j hj
        hS₀_li hnot
      have hmem' : insert j S₀ ∈ indA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli'⟩
      have hle := hS₀_max (insert j S₀) hmem'
      rw [Finset.card_insert_of_notMem hj] at hle
      omega
  -- Extend `S₀L = Sum.inl '' S₀` to a maximal linearly independent subset `T` of `Fin m ⊕ Fin k`.
  let S₀L : Finset (Fin m ⊕ Fin k) := S₀.map ⟨Sum.inl, Sum.inl_injective⟩
  have hS₀L_li : LinearIndependent (ZMod 2) (fun s : S₀L => col s.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ j : S₀, c ⟨Sum.inl j.val, Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩ •
        col (Sum.inl j.val) = 0 := by
      rw [← hc]
      refine Finset.sum_bij (fun (j : S₀) _ =>
        (⟨Sum.inl j.val, Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩ : S₀L)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
      · intro b _
        rcases Finset.mem_map.mp b.property with ⟨j, hj, hjb⟩
        exact ⟨⟨j, hj⟩, Finset.mem_univ _, Subtype.ext hjb⟩
      · intro _ _; rfl
    have h0 := Fintype.linearIndependent_iff.mp hS₀_li _ hc'
    intro s
    rcases Finset.mem_map.mp s.property with ⟨j, hj, hjs⟩
    have hseq : s = ⟨Sum.inl j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩ := Subtype.ext hjs.symm
    rw [hseq]; exact h0 ⟨j, hj⟩
  let indT : Finset (Finset (Fin m ⊕ Fin k)) :=
    Finset.univ.filter fun T => S₀L ⊆ T ∧ LinearIndependent (ZMod 2) (fun s : T => col s.val)
  have hT_ne : indT.Nonempty :=
    ⟨S₀L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl, hS₀L_li⟩⟩
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image indT Finset.card hT_ne
  obtain ⟨hS₀L_sub, hT_li⟩ := (Finset.mem_filter.mp hT_mem).2
  have hT_span : Submodule.span (ZMod 2) (Set.range fun s : T => col s.val) = ⊤ := by
    rw [eq_top_iff, ← hcol_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    by_cases hs : s ∈ T
    · exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    · by_contra hnot
      have hli' := linearIndependent_insert_finset col T s hs hT_li hnot
      have hmem' : insert s T ∈ indT :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀L_sub.trans (Finset.subset_insert s T), hli'⟩
      have hle := hT_max (insert s T) hmem'
      rw [Finset.card_insert_of_notMem hs] at hle
      omega
  -- `T` is a basis of `Fin m → ZMod 2`, so `T.card = m`.
  let basT : Module.Basis T (ZMod 2) (Fin m → ZMod 2) :=
    Module.Basis.mk hT_li (le_of_eq hT_span.symm)
  have hT_card : T.card = m := by
    have hcard : Fintype.card (Fin m → ZMod 2) = Fintype.card (T → ZMod 2) :=
      Fintype.card_congr basT.equivFun.toEquiv
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_coe] at hcard
    exact (Nat.pow_right_injective (by decide : 1 < 2) hcard).symm
  -- No element `Sum.inl j` with `j ∉ S₀` can belong to `T`.
  have hT_no_extra_inl : ∀ j : Fin m, Sum.inl j ∈ T → j ∈ S₀ := by
    intro j hjT
    by_contra hjnot
    have hsp := hS₀_spanA j
    have hspT : col (Sum.inl j) ∈
        Submodule.span (ZMod 2) (Set.range fun s : (T.erase (Sum.inl j)) => col s.val) := by
      refine Submodule.span_mono ?_ hsp
      rintro _ ⟨s, rfl⟩
      have hsne : (Sum.inl s.val : Fin m ⊕ Fin k) ≠ Sum.inl j :=
        fun h => hjnot (Sum.inl.inj h ▸ s.property)
      have hsmem : (Sum.inl s.val : Fin m ⊕ Fin k) ∈ T.erase (Sum.inl j) :=
        Finset.mem_erase.mpr ⟨hsne, hS₀L_sub (Finset.mem_map.mpr ⟨s.val, s.property, rfl⟩)⟩
      exact ⟨⟨Sum.inl s.val, hsmem⟩, rfl⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hspT
    rcases hspT with ⟨c, hc⟩
    let c' : T → ZMod 2 := fun s =>
      if h : s.val = Sum.inl j then 1
      else c ⟨s.val, Finset.mem_erase.mpr ⟨h, s.property⟩⟩
    have hsum0 : ∑ s : T, c' s • col s.val = 0 := by
      let jT : T := ⟨Sum.inl j, hjT⟩
      have h1 : (Finset.univ : Finset T) = insert jT (Finset.univ.erase jT) :=
        (Finset.insert_erase (Finset.mem_univ jT)).symm
      rw [h1, Finset.sum_insert (Finset.notMem_erase jT _)]
      have hc'j : c' jT = 1 := by simp [c', jT]
      rw [hc'j, one_smul]
      have hrest : ∑ s ∈ Finset.univ.erase jT, c' s • col s.val = col (Sum.inl j) := by
        rw [← hc, Finsupp.sum_fintype c (fun i a => a • col i.val)
          (fun i => zero_smul (ZMod 2) (col i.val))]
        refine Finset.sum_bij (fun (s : T) hs =>
          (⟨s.val, Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp hs).1 (Subtype.ext h), s.property⟩⟩ :
            T.erase (Sum.inl j))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h
          exact Subtype.ext (congrArg (fun z : T.erase (Sum.inl j) => z.val) h)
        · intro b _
          have hb := Finset.mem_erase.mp b.property
          refine ⟨⟨b.val, hb.2⟩,
            Finset.mem_erase.mpr ⟨fun h => hb.1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩, rfl⟩
        · intro s hs
          have hne : s.val ≠ Sum.inl j := fun h => (Finset.mem_erase.mp hs).1 (Subtype.ext h)
          simp [c', hne]
      rw [hrest]; funext i
      change col (Sum.inl j) i + col (Sum.inl j) i = 0
      exact zmod2_add_self _
    have h0 := Fintype.linearIndependent_iff.mp hT_li c' hsum0 ⟨Sum.inl j, hjT⟩
    simp [c'] at h0
  let T_B : Finset (Fin k) := Finset.univ.filter fun l => Sum.inr l ∈ T
  let T_BR : Finset (Fin m ⊕ Fin k) := T_B.map ⟨Sum.inr, Sum.inr_injective⟩
  have hT_eq : T = S₀L ∪ T_BR := by
    ext s
    simp only [Finset.mem_union, S₀L, T_BR, Finset.mem_map, Function.Embedding.coeFn_mk, T_B,
      Finset.mem_filter, Finset.mem_univ, true_and]
    cases s with
    | inl j =>
      constructor
      · intro h; left; exact ⟨j, hT_no_extra_inl j h, rfl⟩
      · rintro (⟨j', hj', h⟩ | ⟨_, _, h⟩)
        · cases h; exact hS₀L_sub (Finset.mem_map.mpr ⟨j, hj', rfl⟩)
        · cases h
    | inr l =>
      constructor
      · intro h; right; exact ⟨l, h, rfl⟩
      · rintro (⟨_, _, h⟩ | ⟨l', hl', h⟩)
        · cases h
        · cases h; exact hl'
  have hdisj : Disjoint S₀L T_BR := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_map.mp hs1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hs2 with ⟨_, _, h⟩
    cases h
  have hcard_eq : (Finset.univ \ S₀).card = T_B.card := by
    have h1 : T.card = S₀.card + T_B.card := by
      rw [hT_eq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    have h2 : (Finset.univ \ S₀).card + S₀.card = m := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₀), Finset.card_fin]
    omega
  let e : {j : Fin m // j ∈ Finset.univ \ S₀} ≃ {l : Fin k // l ∈ T_B} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_eq])
  let X : Matrix (Fin k) (Fin m) (ZMod 2) := fun l j =>
    if h : j ∈ Finset.univ \ S₀ then if l = (e ⟨j, h⟩).val then 1 else 0 else 0
  refine ⟨X, ?_, ?_⟩
  · -- Show columns of `A' + B' * X` are linearly independent.
    apply isUnit_det_of_linearIndependent_cols
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcol_ABX : ∀ j : Fin m, (fun i => (A' + B' * X) i j) =
        if h : j ∈ Finset.univ \ S₀ then col (Sum.inl j) + col (Sum.inr (e ⟨j, h⟩).val)
        else col (Sum.inl j) := by
      intro j
      funext i
      rw [Matrix.add_apply, Matrix.mul_apply]
      by_cases h : j ∈ Finset.univ \ S₀
      · rw [dite_eq_left h, Pi.add_apply]
        congr 1
        rw [Finset.sum_eq_single (e ⟨j, h⟩).val]
        · simp only [X, col, h, ↓reduceDIte, ↓reduceIte, mul_one]
        · intro l _ hl; simp only [X, h, ↓reduceDIte, hl, ↓reduceIte, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [dite_eq_right h]
        have h0 : ∑ l : Fin k, B' i l * X l j = 0 := by
          apply Finset.sum_eq_zero; intro l _; simp only [X, h, ↓reduceDIte, mul_zero]
        rw [h0, add_zero]
    simp_rw [hcol_ABX] at hc
    -- First show `c j = 0` for all `j ∉ S₀` by writing every `col (Sum.inl j)` in `S₀L`.
    have hc_out : ∀ j : Fin m, (h : j ∈ Finset.univ \ S₀) → c j = 0 := by
      have h_in_span : ∀ j : Fin m, ∃ d : S₀ → ZMod 2,
          col (Sum.inl j) = ∑ s : S₀, d s • col (Sum.inl s.val) := by
        intro j
        have hsp := hS₀_spanA j
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hsp
        rcases hsp with ⟨d, hd⟩
        refine ⟨d, hd.symm.trans ?_⟩
        rw [Finsupp.sum_fintype d (fun i a => a • col (Sum.inl i.val))
          (fun i => zero_smul (ZMod 2) (col (Sum.inl i.val)))]
      choose d hd using h_in_span
      let a_coeff : S₀ → ZMod 2 := fun s => ∑ j : Fin m, c j * d j s
      have hhc : (∑ s : S₀, a_coeff s • col (Sum.inl s.val)) +
          ∑ j : {j : Fin m // j ∈ Finset.univ \ S₀}, c j.val • col (Sum.inr (e j).val) = 0 := by
        rw [← hc]
        have hsplit1 : ∑ j : Fin m, c j • (if h : j ∈ Finset.univ \ S₀ then
              col (Sum.inl j) + col (Sum.inr (e ⟨j, h⟩).val) else col (Sum.inl j)) =
            (∑ j : Fin m, c j • col (Sum.inl j)) +
            ∑ j : Fin m,
              if h : j ∈ Finset.univ \ S₀ then c j • col (Sum.inr (e ⟨j, h⟩).val) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : j ∈ Finset.univ \ S₀
          · simp [h, smul_add]
          · simp [h]
        rw [hsplit1]
        congr 1
        · calc ∑ s : S₀, a_coeff s • col (Sum.inl s.val)
              = ∑ s : S₀, ∑ j : Fin m, (c j * d j s) • col (Sum.inl s.val) := by
                refine Finset.sum_congr rfl fun s _ => ?_
                simp [a_coeff, Finset.sum_smul]
            _ = ∑ j : Fin m, ∑ s : S₀, c j • (d j s • col (Sum.inl s.val)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
                rw [mul_smul]
            _ = ∑ j : Fin m, c j • col (Sum.inl j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← Finset.smul_sum, ← hd j]
        · symm
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ S₀))
            (fun j _ hj => dite_eq_right hj)]
          rw [← Finset.sum_attach (Finset.univ \ S₀)]
          refine Finset.sum_congr rfl fun j _ => dite_eq_left j.property
      -- Express `hhc` as a linear combination over `T`!
      let coeffT : T → ZMod 2 := fun s =>
        match h : s.val with
        | Sum.inl j => a_coeff ⟨j, hT_no_extra_inl j (h ▸ s.property)⟩
        | Sum.inr l => c (e.symm ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ s.property⟩⟩).val
      have hT_sum : ∑ s : T, coeffT s • col s.val = 0 := by
        rw [← hhc]
        have h1 : (∑ s : T, coeffT s • col s.val) =
            (∑ s ∈ (Finset.univ : Finset T).filter (fun x => x.val ∈ S₀L), coeffT s • col s.val) +
            (∑ s ∈ (Finset.univ : Finset T).filter (fun x => x.val ∉ S₀L), coeffT s • col s.val) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [h1]
        congr 1
        · symm
          refine Finset.sum_bij
            (fun (s : S₀) _ => (⟨Sum.inl s.val,
              hS₀L_sub (Finset.mem_map.mpr ⟨s.val, s.property, rfl⟩)⟩ : T))
            (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_map.mpr ⟨s.val, s.property, rfl⟩⟩)
            (fun a _ b _ h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
            (fun t ht => by
              rcases Finset.mem_map.mp (Finset.mem_filter.mp ht).2 with ⟨j, hj, hjt⟩
              exact ⟨⟨j, hj⟩, Finset.mem_univ _, Subtype.ext hjt⟩)
            (fun s _ => by simp [coeffT])
        · symm
          refine Finset.sum_bij
            (fun (j : {j : Fin m // j ∈ Finset.univ \ S₀}) _ =>
              (⟨Sum.inr (e j).val, (Finset.mem_filter.mp (e j).property).2⟩ : T))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              intro hm; rcases Finset.mem_map.mp hm with ⟨_, _, h⟩; cases h⟩)
            (fun a _ b _ h => e.injective (Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))))
            (fun t ht => by
              cases htv : t.val with
              | inl j =>
                exfalso; apply (Finset.mem_filter.mp ht).2
                exact Finset.mem_map.mpr ⟨j, hT_no_extra_inl j (htv ▸ t.property), htv.symm⟩
              | inr l =>
                have hl : l ∈ T_B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htv ▸ t.property⟩
                refine ⟨e.symm ⟨l, hl⟩, Finset.mem_univ _, Subtype.ext ?_⟩
                simp [htv])
            (fun j _ => by simp [coeffT])
      have h0 := Fintype.linearIndependent_iff.mp hT_li coeffT hT_sum
      intro j hj
      let l := e ⟨j, hj⟩
      have hlT : Sum.inr l.val ∈ T := (Finset.mem_filter.mp l.property).2
      have := h0 ⟨Sum.inr l.val, hlT⟩
      simpa [coeffT, l] using this
    -- Plug `hc_out` back into `hc` to prove `c j = 0` for `j ∈ S₀`.
    have hc_in : ∑ s : S₀, c s.val • col (Sum.inl s.val) = 0 := by
      rw [← hc]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ S₀)]
      · rw [Finset.sum_coe_sort S₀ (fun j => c j • col (Sum.inl j))]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hnot : j ∉ Finset.univ \ S₀ := by simp [hj]
        rw [dite_eq_right hnot]
      · intro j _ hj
        have hmem : j ∈ Finset.univ \ S₀ := by simp [hj]
        rw [dite_eq_left hmem, hc_out j hmem, zero_smul]
    have h0_in := Fintype.linearIndependent_iff.mp hS₀_li _ hc_in
    intro j
    by_cases hj : j ∈ S₀
    · exact h0_in ⟨j, hj⟩
    · exact hc_out j (by simp [hj])
  · rw [fromBlocksFin'_mul]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add]

/-- Exact `m < n` statement of Lemma `lem:invertible_upper_block_2` (`main.tex`
L862–882). -/
theorem lem_invertible_upper_block_lt {n m : ℕ} (hmn : m < n)
    (M : GL (Fin n) (ZMod 2)) :
    let k := n - m
    let σ : Fin (m + k) ≃ Fin n := finCongr (by omega)
    let M' := Matrix.reindex σ.symm σ.symm M.val
    let A' : Matrix (Fin m) (Fin m) (ZMod 2) := fun i j => M' (Fin.castAdd k i) (Fin.castAdd k j)
    let B' : Matrix (Fin m) (Fin k) (ZMod 2) := fun i j => M' (Fin.castAdd k i) (Fin.natAdd m j)
    let C' : Matrix (Fin k) (Fin m) (ZMod 2) := fun i j => M' (Fin.natAdd m i) (Fin.castAdd k j)
    let D' : Matrix (Fin k) (Fin k) (ZMod 2) := fun i j => M' (Fin.natAdd m i) (Fin.natAdd m j)
    ∃ X : Matrix (Fin k) (Fin m) (ZMod 2),
      IsUnit (A' + B' * X).det ∧
      M' * fromBlocksFin' 1 0 X 1 = fromBlocksFin' (A' + B' * X) B' (C' + D' * X) D' := by
  intro k σ M' A' B' C' D'
  have hM'_eq : M' = fromBlocksFin' A' B' C' D' := by
    ext i j
    rw [fromBlocksFin'_apply]
    cases hi : finSumFinEquiv.symm i with
    | inl a =>
      have hia : i = Fin.castAdd k a := by
        rw [← finSumFinEquiv_apply_left, ← hi, Equiv.apply_symm_apply]
      cases hj : finSumFinEquiv.symm j with
      | inl b =>
        have hjb : j = Fin.castAdd k b := by
          rw [← finSumFinEquiv_apply_left, ← hj, Equiv.apply_symm_apply]
        rw [hia, hjb]; rfl
      | inr b =>
        have hjb : j = Fin.natAdd m b := by
          rw [← finSumFinEquiv_apply_right, ← hj, Equiv.apply_symm_apply]
        rw [hia, hjb]; rfl
    | inr a =>
      have hia : i = Fin.natAdd m a := by
        rw [← finSumFinEquiv_apply_right, ← hi, Equiv.apply_symm_apply]
      cases hj : finSumFinEquiv.symm j with
      | inl b =>
        have hjb : j = Fin.castAdd k b := by
          rw [← finSumFinEquiv_apply_left, ← hj, Equiv.apply_symm_apply]
        rw [hia, hjb]; rfl
      | inr b =>
        have hjb : j = Fin.natAdd m b := by
          rw [← finSumFinEquiv_apply_right, ← hj, Equiv.apply_symm_apply]
        rw [hia, hjb]; rfl
  have hdet : IsUnit (fromBlocksFin' A' B' C' D').det := by
    rw [← hM'_eq, Matrix.det_reindex_self]
    exact (Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit
  rw [hM'_eq]
  exact lem_invertible_upper_block A' B' C' D' hdet

/-! ### Lemma `lem:schur`: Schur complement factorization -/

/-- **Lemma (`lem:schur`, general commutative ring)**: Schur complement factorization
`[[A, B], [C, D]] = [[I, 0], [CA⁻¹, I]] * [[A, 0], [0, S]] * [[I, A⁻¹B], [0, I]]` where
`S = D - C A⁻¹ B`. -/
theorem lem_schur {R : Type*} [CommRing R] {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k]
    (A : Matrix m m R) [Invertible A] (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R) :
    Matrix.fromBlocks A B C D =
      Matrix.fromBlocks 1 0 (C * ⅟A) 1 *
      Matrix.fromBlocks A 0 0 (D - C * ⅟A * B) *
      Matrix.fromBlocks 1 (⅟A * B) 0 1 := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  · rw [← Matrix.mul_assoc, mul_invOf_self, Matrix.one_mul]
  · rw [Matrix.mul_assoc, invOf_mul_self, Matrix.mul_one]
  · rw [Matrix.mul_assoc C, invOf_mul_self, Matrix.mul_one, ← Matrix.mul_assoc,
      add_comm, sub_add_cancel]

/-- Binary `ZMod 2` `fromBlocksFin` form of Lemma `lem:schur`. -/
theorem lem_schur_zmod2 {m : ℕ} (A : GL (Fin m) (ZMod 2))
    (B C D : Matrix (Fin m) (Fin m) (ZMod 2)) :
    fromBlocksFin A.val B C D =
      (lowerAddGL (C * A.inv)).val *
      fromBlocksFin A.val 0 0 (D + C * A.inv * B) *
      (upperAddGL (A.inv * B)).val := by
  rw [lowerAddGL_val, upperAddGL_val]
  rw [fromBlocksFin_mul, fromBlocksFin_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have h1 : A.val * (A.inv * B) = B := by rw [← Matrix.mul_assoc, A.val_inv, Matrix.one_mul]
  have h2 : C * A.inv * A.val = C := by rw [Matrix.mul_assoc, A.inv_val, Matrix.mul_one]
  have h3 : C * (A.inv * B) + (D + C * A.inv * B) = D := by
    rw [← Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply]
    generalize (C * A.inv * B) i j = x
    calc x + (D i j + x) = D i j + (x + x) := by ring
      _ = D i j := by rw [zmod2_add_self, add_zero]
  rw [h1, h2, h3]

/-- When `M = [[A, B], [C, D]]` and `A` are both invertible over `ZMod 2`, the Schur complement
`S = D + C A⁻¹ B` is also invertible. -/
private theorem isUnit_schur_complement {m : ℕ} (A : GL (Fin m) (ZMod 2))
    (B C D : Matrix (Fin m) (Fin m) (ZMod 2)) (hM : IsUnit (fromBlocksFin A.val B C D).det) :
    IsUnit (D + C * A.inv * B).det := by
  rw [lem_schur_zmod2 A B C D, Matrix.det_mul, Matrix.det_mul] at hM
  have hdet_diag : (fromBlocksFin A.val 0 0 (D + C * A.inv * B)).det =
      A.val.det * (D + C * A.inv * B).det := by
    have h : fromBlocksFin A.val 0 0 (D + C * A.inv * B) =
        (Matrix.fromBlocks A.val 0 0 (D + C * A.inv * B)).reindex
          finSumFinEquiv finSumFinEquiv := by
      ext i j; rw [fromBlocksFin_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [h, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
  rw [hdet_diag] at hM
  have hL : IsUnit (lowerAddGL (C * A.inv)).val.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (lowerAddGL _).isUnit
  have hU : IsUnit (upperAddGL (A.inv * B)).val.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (upperAddGL _).isUnit
  have hA : IsUnit A.val.det := (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  exact (IsUnit.mul_iff.mp ((IsUnit.mul_iff.mp ((IsUnit.mul_iff.mp hM).1)).2)).2

/-! ### Theorem `thm:ten_layers`: 10-layer CNOT circuit when top-left block is invertible -/

private theorem fromBlocksFin_eq_fromBlocksFin' {m : ℕ}
    (A B C D : Matrix (Fin m) (Fin m) (ZMod 2)) :
    fromBlocksFin A B C D = fromBlocksFin' A B C D := by
  ext i j; rw [fromBlocksFin_apply, fromBlocksFin'_apply]

/-- Helper extracting the four `m × m` blocks of a `(2m × 2m)` matrix. -/
private theorem eq_fromBlocksFin {m : ℕ} (M : Matrix (Fin (m + m)) (Fin (m + m)) (ZMod 2)) :
    M = fromBlocksFin
      (fun i j => M (Fin.castAdd m i) (Fin.castAdd m j))
      (fun i j => M (Fin.castAdd m i) (Fin.natAdd m j))
      (fun i j => M (Fin.natAdd m i) (Fin.castAdd m j))
      (fun i j => M (Fin.natAdd m i) (Fin.natAdd m j)) := by
  ext i j
  have hf := fromBlocksFin_apply
    (fun i j => M (Fin.castAdd m i) (Fin.castAdd m j))
    (fun i j => M (Fin.castAdd m i) (Fin.natAdd m j))
    (fun i j => M (Fin.natAdd m i) (Fin.castAdd m j))
    (fun i j => M (Fin.natAdd m i) (Fin.natAdd m j)) i j
  rw [hf]
  cases hi : finSumFinEquiv.symm i with
  | inl a =>
    have hia : i = Fin.castAdd m a := by
      rw [← finSumFinEquiv_apply_left, ← hi, Equiv.apply_symm_apply]
    cases hj : finSumFinEquiv.symm j with
    | inl b =>
      have hjb : j = Fin.castAdd m b := by
        rw [← finSumFinEquiv_apply_left, ← hj, Equiv.apply_symm_apply]
      rw [hia, hjb]; rfl
    | inr b =>
      have hjb : j = Fin.natAdd m b := by
        rw [← finSumFinEquiv_apply_right, ← hj, Equiv.apply_symm_apply]
      rw [hia, hjb]; rfl
  | inr a =>
    have hia : i = Fin.natAdd m a := by
      rw [← finSumFinEquiv_apply_right, ← hi, Equiv.apply_symm_apply]
    cases hj : finSumFinEquiv.symm j with
    | inl b =>
      have hjb : j = Fin.castAdd m b := by
        rw [← finSumFinEquiv_apply_left, ← hj, Equiv.apply_symm_apply]
      rw [hia, hjb]; rfl
    | inr b =>
      have hjb : j = Fin.natAdd m b := by
        rw [← finSumFinEquiv_apply_right, ← hj, Equiv.apply_symm_apply]
      rw [hia, hjb]; rfl

/-- Algebraic Eq. `fig:p2` identity: given `A * S = P * Q * P⁻¹ * Q⁻¹`, the 10 alternating
upper/lower block additions multiply to `[[A, B], [C, D]]`. -/
private theorem eq_ten_layer_gl_prod {m : ℕ} (A S P Q : GL (Fin m) (ZMod 2))
    (B C D : Matrix (Fin m) (Fin m) (ZMod 2))
    (hS : S.val = D + C * A.inv * B)
    (hcomm : A * S = P * Q * P⁻¹ * Q⁻¹) :
    fromBlocksFin A.val B C D =
      (lowerAddGL (C * A.inv) *
       upperAddGL A.val *
       lowerAddGL A.inv *
       upperAddGL (P.val + A.val) *
       lowerAddGL P.inv *
       upperAddGL ((Q * P⁻¹).inv + P.val) *
       lowerAddGL (Q * P⁻¹).val *
       upperAddGL (Q.inv + (Q * P⁻¹).inv) *
       lowerAddGL Q.val *
       upperAddGL (A.inv * B + Q.inv)).val := by
  have hswap : swapBlocksGL m * swapBlocksGL m = 1 := swapBlocksGL_mul_self m
  -- Expand the 4 middle `blockDiagGL` factors using `fig:M-M` (`blockDiag_*_eq_upper_layers`).
  have h1 : blockDiagGL A A⁻¹ =
      upperAddGL A.val * lowerAddGL A.inv * upperAddGL A.val * swapBlocksGL m := by
    simpa [inv_inv] using (blockDiag_inv_mul_eq_upper_layers A⁻¹).symm
  have h2 : blockDiagGL P⁻¹ P =
      swapBlocksGL m * upperAddGL P.val * lowerAddGL P.inv * upperAddGL P.val := by
    simpa [inv_inv] using (blockDiag_mul_inv_eq_upper_layers P⁻¹).symm
  have h3 : blockDiagGL (P * Q⁻¹) (Q * P⁻¹) =
      upperAddGL (Q * P⁻¹).inv * lowerAddGL (Q * P⁻¹).val * upperAddGL (Q * P⁻¹).inv *
        swapBlocksGL m := by
    have hinv : (Q * P⁻¹)⁻¹ = P * Q⁻¹ := by group
    simpa [hinv] using (blockDiag_inv_mul_eq_upper_layers (Q * P⁻¹)).symm
  have h4 : blockDiagGL Q Q⁻¹ =
      swapBlocksGL m * upperAddGL Q.inv * lowerAddGL Q.val * upperAddGL Q.inv :=
    (blockDiag_mul_inv_eq_upper_layers Q).symm
  have hmid : blockDiagGL A S =
      blockDiagGL A A⁻¹ * blockDiagGL P⁻¹ P *
        blockDiagGL (P * Q⁻¹) (Q * P⁻¹) * blockDiagGL Q Q⁻¹ := by
    simp only [blockDiagGL_mul]
    congr 1
    · group
    · calc S = A⁻¹ * (A * S) := by group
        _ = A⁻¹ * (P * Q * P⁻¹ * Q⁻¹) := by rw [hcomm]
        _ = A⁻¹ * P * (Q * P⁻¹) * Q⁻¹ := by group
  have h10 : lowerAddGL (C * A.inv) * blockDiagGL A S * upperAddGL (A.inv * B) =
      lowerAddGL (C * A.inv) *
      upperAddGL A.val *
      lowerAddGL A.inv *
      upperAddGL (P.val + A.val) *
      lowerAddGL P.inv *
      upperAddGL ((Q * P⁻¹).inv + P.val) *
      lowerAddGL (Q * P⁻¹).val *
      upperAddGL (Q.inv + (Q * P⁻¹).inv) *
      lowerAddGL Q.val *
      upperAddGL (A.inv * B + Q.inv) := by
    rw [hmid, h1, h2, h3, h4]
    calc lowerAddGL (C * A.inv) *
          (upperAddGL A.val * lowerAddGL A.inv * upperAddGL A.val * swapBlocksGL m *
           (swapBlocksGL m * upperAddGL P.val * lowerAddGL P.inv * upperAddGL P.val) *
           (upperAddGL (Q * P⁻¹).inv * lowerAddGL (Q * P⁻¹).val * upperAddGL (Q * P⁻¹).inv *
             swapBlocksGL m) *
           (swapBlocksGL m * upperAddGL Q.inv * lowerAddGL Q.val * upperAddGL Q.inv)) *
          upperAddGL (A.inv * B)
        = lowerAddGL (C * A.inv) * upperAddGL A.val * lowerAddGL A.inv *
          (upperAddGL A.val * ((swapBlocksGL m * swapBlocksGL m) * upperAddGL P.val)) *
          lowerAddGL P.inv *
          (upperAddGL P.val * upperAddGL (Q * P⁻¹).inv) *
          lowerAddGL (Q * P⁻¹).val *
          (upperAddGL (Q * P⁻¹).inv * ((swapBlocksGL m * swapBlocksGL m) * upperAddGL Q.inv)) *
          lowerAddGL Q.val *
          (upperAddGL Q.inv * upperAddGL (A.inv * B)) := by simp only [mul_assoc]
      _ = _ := by
          rw [hswap, one_mul, one_mul, upperAddGL_mul, upperAddGL_mul, upperAddGL_mul,
            upperAddGL_mul]
  rw [← h10]
  rw [lem_schur_zmod2 A B C D, ← hS]
  simp only [Units.val_mul, blockDiagGL_val]

/-- **Theorem (`thm:ten_layers`)**: for `m ≥ 3` and any invertible `(2m × 2m)` binary matrix `M`
whose principal top-left `m × m` block is invertible, `linearPermUnitary M` is implemented by a
CNOT circuit of commutative depth `10` with zero ancillas. -/
theorem thm_ten_layers {m : ℕ} (hm : 3 ≤ m) (M : GL (Fin (m + m)) (ZMod 2))
    (hA : IsUnit (Matrix.of fun i j : Fin m => M.val (Fin.castAdd m i) (Fin.castAdd m j)).det) :
    ∃ C : LayeredCircuit cnotGateSet (m + m),
      C.depth = 10 ∧ C.matrix = linearPermUnitary M := by
  let A_mat : Matrix (Fin m) (Fin m) (ZMod 2) :=
    fun i j => M.val (Fin.castAdd m i) (Fin.castAdd m j)
  let B : Matrix (Fin m) (Fin m) (ZMod 2) :=
    fun i j => M.val (Fin.castAdd m i) (Fin.natAdd m j)
  let C_mat : Matrix (Fin m) (Fin m) (ZMod 2) :=
    fun i j => M.val (Fin.natAdd m i) (Fin.castAdd m j)
  let D : Matrix (Fin m) (Fin m) (ZMod 2) :=
    fun i j => M.val (Fin.natAdd m i) (Fin.natAdd m j)
  let A : GL (Fin m) (ZMod 2) := ((Matrix.isUnit_iff_isUnit_det A_mat).mpr hA).unit
  have hM_blocks : M.val = fromBlocksFin A.val B C_mat D := eq_fromBlocksFin M.val
  have hM_unit : IsUnit (fromBlocksFin A.val B C_mat D).det := by
    rw [← hM_blocks]; exact (Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit
  have hS_unit : IsUnit (D + C_mat * A.inv * B).det :=
    isUnit_schur_complement A B C_mat D hM_unit
  let S : GL (Fin m) (ZMod 2) := ((Matrix.isUnit_iff_isUnit_det _).mpr hS_unit).unit
  rcases isCommutator_iff.mp (thm_commutator hm (A * S)) with ⟨P, Q, hPQ⟩
  -- Build the exact 10-layer circuit from Eq. `fig:p2` (applied right-to-left in matrix product).
  let layers10 : List (Circuit (m + m)) :=
    [ upperAddLayer (A.inv * B + Q.inv),
      lowerAddLayer Q.val,
      upperAddLayer (Q.inv + (Q * P⁻¹).inv),
      lowerAddLayer (Q * P⁻¹).val,
      upperAddLayer ((Q * P⁻¹).inv + P.val),
      lowerAddLayer P.inv,
      upperAddLayer (P.val + A.val),
      lowerAddLayer A.inv,
      upperAddLayer A.val,
      lowerAddLayer (C_mat * A.inv) ]
  let circ : LayeredCircuit cnotGateSet (m + m) :=
    { layers := layers10
      isCommuting := by
        intro L hL
        simp only [layers10, List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact isCommutingLayer_upperAddLayer _
        · exact isCommutingLayer_lowerAddLayer _
        · exact isCommutingLayer_upperAddLayer _
        · exact isCommutingLayer_lowerAddLayer _
        · exact isCommutingLayer_upperAddLayer _
        · exact isCommutingLayer_lowerAddLayer _
        · exact isCommutingLayer_upperAddLayer _
        · exact isCommutingLayer_lowerAddLayer _
        · exact isCommutingLayer_upperAddLayer _
        · exact isCommutingLayer_lowerAddLayer _ }
  refine ⟨circ, by simp [circ, layers10, LayeredCircuit.depth_eq_layers_length], ?_⟩
  have hmat_circ : circ.matrix =
      linearPermUnitary
        (lowerAddGL (C_mat * A.inv) *
         upperAddGL A.val *
         lowerAddGL A.inv *
         upperAddGL (P.val + A.val) *
         lowerAddGL P.inv *
         upperAddGL ((Q * P⁻¹).inv + P.val) *
         lowerAddGL (Q * P⁻¹).val *
         upperAddGL (Q.inv + (Q * P⁻¹).inv) *
         lowerAddGL Q.val *
         upperAddGL (A.inv * B + Q.inv)) := by
    rw [LayeredCircuit.matrix_eq_flatten]
    simp only [circ, layers10, List.flatten_cons, List.flatten_nil, List.append_nil,
      Circuit.matrix_append, matrix_upperAddLayer, matrix_lowerAddLayer,
      ← linearPermUnitary_mul, mul_assoc]
  rw [hmat_circ]
  congr 1
  apply Units.ext
  rw [hM_blocks]
  exact (eq_ten_layer_gl_prod A S P Q B C_mat D rfl hPQ).symm

/-! ### Small dimensions `m = 0, 1, 2` and Corollary `cor:main_linear` -/

/-- Every `2 × 2` invertible binary matrix has a CNOT circuit of commutative depth `3`. -/
private theorem gl_fin2_cnot_depth_three (M : GL (Fin 2) (ZMod 2)) :
    ∃ C : LayeredCircuit cnotGateSet 2,
      C.depth = 3 ∧ C.matrix = linearPermUnitary M := by
  let L : GL (Fin 2) (ZMod 2) := lowerAddGL (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
  let U : GL (Fin 2) (ZMod 2) := upperAddGL (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
  let cL : LayeredCircuit cnotGateSet 2 :=
    LayeredCircuit.single (lowerAddLayer (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)))
      (isCommutingLayer_lowerAddLayer _)
  let cU : LayeredCircuit cnotGateSet 2 :=
    LayeredCircuit.single (upperAddLayer (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)))
      (isCommutingLayer_upperAddLayer _)
  have hLval : L.val = !![(1 : ZMod 2), 0; 1, 1] := by
    ext i j; simp only [L, lowerAddGL_val, fromBlocksFin_apply]
    fin_cases i <;> fin_cases j <;> decide
  have hUval : U.val = !![(1 : ZMod 2), 1; 0, 1] := by
    ext i j; simp only [U, upperAddGL_val, fromBlocksFin_apply]
    fin_cases i <;> fin_cases j <;> decide
  have hdet : M.val.det = 1 := by
    have hu : IsUnit M.val.det := (Matrix.isUnit_iff_isUnit_det _).mp M.isUnit
    rcases zmod2_eq_zero_or_one M.val.det with h0 | h1
    · rw [h0] at hu; exact absurd hu not_isUnit_zero
    · exact h1
  have hcases : M = 1 ∨ M = L ∨ M = U ∨ M = L * U ∨ M = U * L ∨ M = L * U * L := by
    have hdet' : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hdet
    rcases zmod2_eq_zero_or_one (M.val 0 0) with h00 | h00 <;>
      rcases zmod2_eq_zero_or_one (M.val 0 1) with h01 | h01 <;>
      rcases zmod2_eq_zero_or_one (M.val 1 0) with h10 | h10 <;>
      rcases zmod2_eq_zero_or_one (M.val 1 1) with h11 | h11
    all_goals
      try (simp [h00, h01, h10, h11] at hdet'; done)
    · -- 0, 1, 1, 0 = L * U * L
      right; right; right; right; right
      apply Units.ext; simp only [Units.val_mul, hLval, hUval]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [h00, h01, h10, h11, Matrix.mul_apply, zmod2_add_self]
    · -- 0, 1, 1, 1 = U * L
      right; right; right; right; left
      apply Units.ext; simp only [Units.val_mul, hLval, hUval]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [h00, h01, h10, h11, Matrix.mul_apply, zmod2_add_self]
    · -- 1, 0, 0, 1 = 1
      left
      apply Units.ext
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    · -- 1, 0, 1, 1 = L
      right; left
      apply Units.ext; rw [hLval]
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    · -- 1, 1, 0, 1 = U
      right; right; left
      apply Units.ext; rw [hUval]
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    · -- 1, 1, 1, 0 = L * U
      right; right; right; left
      apply Units.ext; simp only [Units.val_mul, hLval, hUval]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [h00, h01, h10, h11, Matrix.mul_apply, zmod2_add_self]
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨(LayeredCircuit.empty cnotGateSet 2).padEmpty 3, by simp, ?_⟩
    simp [linearPermUnitary_one]
  · refine ⟨cL.padEmpty 2, by simp [cL], ?_⟩
    simp [cL, matrix_lowerAddLayer, L]
  · refine ⟨cU.padEmpty 2, by simp [cU], ?_⟩
    simp [cU, matrix_upperAddLayer, U]
  · refine ⟨(cU.append cL).padEmpty 1, by simp [cL, cU], ?_⟩
    simp [cL, cU, matrix_lowerAddLayer, matrix_upperAddLayer, linearPermUnitary_mul, L, U]
  · refine ⟨(cL.append cU).padEmpty 1, by simp [cL, cU], ?_⟩
    simp [cL, cU, matrix_lowerAddLayer, matrix_upperAddLayer, linearPermUnitary_mul, L, U]
  · refine ⟨(cL.append cU).append cL, by simp [cL, cU], ?_⟩
    simp [cL, cU, matrix_lowerAddLayer, matrix_upperAddLayer, linearPermUnitary_mul, L, U,
      mul_assoc]

/-- Parallel execution of two equal-depth CNOT circuits on the two disjoint halves of `Fin (m + m)`
implements the block-diagonal linear operator `A ⊕ B` in the same commutative depth. -/
private theorem blockDiagGL_layeredCircuit {m d : ℕ} (A B : GL (Fin m) (ZMod 2))
    (CA : LayeredCircuit cnotGateSet m) (CB : LayeredCircuit cnotGateSet m)
    (hAd : CA.depth = d) (hBd : CB.depth = d)
    (hAm : CA.matrix = linearPermUnitary A) (hBm : CB.matrix = linearPermUnitary B) :
    ∃ C : LayeredCircuit cnotGateSet (m + m),
      C.depth = d ∧ C.matrix = linearPermUnitary (blockDiagGL A B) := by
  let fL : Fin m ↪ Fin (m + m) := Fin.castAddEmb m
  let fR : Fin m ↪ Fin (m + m) := Fin.natAddEmb m
  have hdisj : ∀ (i j : Fin m), fL i ≠ fR j := by
    intro i j h; have := congrArg Fin.val h; simp [fL, fR] at this; omega
  let zipLayers : List (Circuit m) → List (Circuit m) → List (Circuit (m + m)) :=
    List.zipWith fun L₁ L₂ => Circuit.embed fL L₁ ++ Circuit.embed fR L₂
  have hzip_len : ∀ Ls₁ Ls₂ : List (Circuit m), Ls₁.length = Ls₂.length →
      (zipLayers Ls₁ Ls₂).length = Ls₁.length := by
    intro Ls₁ Ls₂ hlen; simp [zipLayers, hlen]
  have hzip_comm : ∀ (L₁ L₂ : Circuit m),
      IsCommutingLayer cnotGateSet L₁ → IsCommutingLayer cnotGateSet L₂ →
      IsCommutingLayer cnotGateSet (Circuit.embed fL L₁ ++ Circuit.embed fR L₂) := by
    intro L₁ L₂ h₁ h₂
    have h₁' := h₁.embed fL
    have h₂' := h₂.embed fR
    refine ⟨?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg1 | hg2
      · exact h₁'.isOver g hg1
      · exact h₂'.isOver g hg2
    · intro g₁ hg₁ g₂ hg₂
      rcases List.mem_append.mp hg₁ with hg₁ | hg₁ <;>
        rcases List.mem_append.mp hg₂ with hg₂ | hg₂
      · exact h₁'.commute g₁ hg₁ g₂ hg₂
      · rcases (Circuit.mem_embed fL).mp hg₁ with ⟨a, _, rfl⟩
        rcases (Circuit.mem_embed fR).mp hg₂ with ⟨b, _, rfl⟩
        rw [PlacedGate.matrix_embed, PlacedGate.matrix_embed]
        exact place_commute_of_disjoint fL fR hdisj a.matrix b.matrix
      · rcases (Circuit.mem_embed fR).mp hg₁ with ⟨a, _, rfl⟩
        rcases (Circuit.mem_embed fL).mp hg₂ with ⟨b, _, rfl⟩
        rw [PlacedGate.matrix_embed, PlacedGate.matrix_embed]
        exact (place_commute_of_disjoint fL fR hdisj b.matrix a.matrix).symm
      · exact h₂'.commute g₁ hg₁ g₂ hg₂
  have hcomm_LR : ∀ (L₁ L₂ : Circuit m),
      Commute (Circuit.embed fL L₁).matrix (Circuit.embed fR L₂).matrix := by
    intro L₁ L₂
    rw [Circuit.matrix_embed, Circuit.matrix_embed]
    exact place_commute_of_disjoint fL fR hdisj L₁.matrix L₂.matrix
  have hzip_mat : ∀ Ls₁ Ls₂ : List (Circuit m), Ls₁.length = Ls₂.length →
      Circuit.matrix (zipLayers Ls₁ Ls₂).flatten =
        (Circuit.embed fL Ls₁.flatten).matrix * (Circuit.embed fR Ls₂.flatten).matrix := by
    intro Ls₁
    induction Ls₁ with
    | nil =>
      intro Ls₂ hlen
      cases Ls₂ with
      | nil =>
        simp only [zipLayers, List.zipWith_nil_left, List.flatten_nil, Circuit.matrix_nil,
          Circuit.matrix_embed, map_one, mul_one]
      | cons _ _ => simp at hlen
    | cons L₁ Ls₁ ih =>
      intro Ls₂ hlen
      cases Ls₂ with
      | nil => simp at hlen
      | cons L₂ Ls₂ =>
        change Circuit.matrix ((Circuit.embed fL L₁ ++ Circuit.embed fR L₂) ++
          (zipLayers Ls₁ Ls₂).flatten) = _
        rw [Circuit.matrix_append, Circuit.matrix_append, ih Ls₂ (Nat.succ.inj hlen)]
        have hembL : (Circuit.embed fL (L₁ ++ Ls₁.flatten)).matrix =
            (Circuit.embed fL Ls₁.flatten).matrix * (Circuit.embed fL L₁).matrix := by
          rw [Circuit.matrix_embed, Circuit.matrix_embed, Circuit.matrix_embed,
            Circuit.matrix_append, map_mul]
        have hembR : (Circuit.embed fR (L₂ ++ Ls₂.flatten)).matrix =
            (Circuit.embed fR Ls₂.flatten).matrix * (Circuit.embed fR L₂).matrix := by
          rw [Circuit.matrix_embed, Circuit.matrix_embed, Circuit.matrix_embed,
            Circuit.matrix_append, map_mul]
        rw [List.flatten_cons, List.flatten_cons, hembL, hembR]
        have hc1 := (hcomm_LR L₁ Ls₂.flatten).eq
        have hc3 := (hcomm_LR L₁ L₂).eq
        calc (Circuit.embed fL Ls₁.flatten).matrix * (Circuit.embed fR Ls₂.flatten).matrix *
              ((Circuit.embed fR L₂).matrix * (Circuit.embed fL L₁).matrix)
            = (Circuit.embed fL Ls₁.flatten).matrix *
                ((Circuit.embed fR Ls₂.flatten).matrix * (Circuit.embed fL L₁).matrix) *
                (Circuit.embed fR L₂).matrix := by
              rw [← hc3]; simp only [mul_assoc]
          _ = (Circuit.embed fL Ls₁.flatten).matrix * (Circuit.embed fL L₁).matrix *
                ((Circuit.embed fR Ls₂.flatten).matrix * (Circuit.embed fR L₂).matrix) := by
              rw [← hc1]; simp only [mul_assoc]
  have hlen : CA.layers.length = CB.layers.length := by
    rw [← LayeredCircuit.depth_eq_layers_length, ← LayeredCircuit.depth_eq_layers_length, hAd, hBd]
  let C : LayeredCircuit cnotGateSet (m + m) :=
    { layers := zipLayers CA.layers CB.layers
      isCommuting := by
        intro L hL
        rcases List.mem_iff_getElem.mp hL with ⟨i, hi, rfl⟩
        simp only [zipLayers, List.getElem_zipWith]
        exact hzip_comm _ _ (CA.isCommuting _ (List.getElem_mem _))
          (CB.isCommuting _ (List.getElem_mem _)) }
  refine ⟨C, by rw [LayeredCircuit.depth_eq_layers_length, hzip_len _ _ hlen,
    ← LayeredCircuit.depth_eq_layers_length, hAd], ?_⟩
  rw [LayeredCircuit.matrix_eq_flatten]
  change Circuit.matrix (zipLayers CA.layers CB.layers).flatten =
    linearPermUnitary (blockDiagGL A B)
  rw [hzip_mat _ _ hlen, Circuit.matrix_embed, Circuit.matrix_embed,
    ← LayeredCircuit.matrix_eq_flatten, ← LayeredCircuit.matrix_eq_flatten, hAm, hBm]
  exact place_left_mul_place_right_linearPerm A B

private theorem lowerAddGL_mul_self {m : ℕ} (X : Matrix (Fin m) (Fin m) (ZMod 2)) :
    lowerAddGL X * lowerAddGL X = 1 := by
  apply Units.ext
  simp only [Units.val_mul, lowerAddGL_val, fromBlocksFin_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hXX : X + X = 0 := by ext i j; exact zmod2_add_self _
  rw [hXX, fromBlocksFin_one]; rfl

/-- **Corollary (`cor:main_linear`)**: for every `m : ℕ` and every invertible `(2m × 2m)` binary
matrix `M ∈ GL (Fin (m + m)) (ZMod 2)`, there is a CNOT circuit of commutative depth `11` and
zero ancillas implementing `linearPermUnitary M`. -/
theorem cor_main_linear {m : ℕ} (M : GL (Fin (m + m)) (ZMod 2)) :
    ∃ C : LayeredCircuit cnotGateSet (m + m),
      C.depth = 11 ∧ C.matrix = linearPermUnitary M := by
  by_cases hm3 : 3 ≤ m
  · let A' : Matrix (Fin m) (Fin m) (ZMod 2) := fun i j => M.val (Fin.castAdd m i) (Fin.castAdd m j)
    let B' : Matrix (Fin m) (Fin m) (ZMod 2) := fun i j => M.val (Fin.castAdd m i) (Fin.natAdd m j)
    let C' : Matrix (Fin m) (Fin m) (ZMod 2) := fun i j => M.val (Fin.natAdd m i) (Fin.castAdd m j)
    let D' : Matrix (Fin m) (Fin m) (ZMod 2) := fun i j => M.val (Fin.natAdd m i) (Fin.natAdd m j)
    have hM_eq : M.val = fromBlocksFin' A' B' C' D' :=
      (eq_fromBlocksFin M.val).trans (fromBlocksFin_eq_fromBlocksFin' _ _ _ _)
    have hM_unit : IsUnit (fromBlocksFin' A' B' C' D').det := by
      rw [← hM_eq]; exact (Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit
    rcases lem_invertible_upper_block A' B' C' D' hM_unit with ⟨X, hAX, hprod⟩
    let M' : GL (Fin (m + m)) (ZMod 2) := M * lowerAddGL X
    have hM'_top : (fun i j : Fin m => M'.val (Fin.castAdd m i) (Fin.castAdd m j)) =
        A' + B' * X := by
      ext i j
      have h1 : M'.val = fromBlocksFin' (A' + B' * X) B' (C' + D' * X) D' := by
        simp only [M', Units.val_mul, hM_eq, lowerAddGL_val, fromBlocksFin_eq_fromBlocksFin']
        exact hprod
      rw [h1, fromBlocksFin'_apply]
      simp [← finSumFinEquiv_apply_left]
    rw [← hM'_top] at hAX
    rcases thm_ten_layers hm3 M' hAX with ⟨C10, h10d, h10m⟩
    let C1 : LayeredCircuit cnotGateSet (m + m) :=
      LayeredCircuit.single (lowerAddLayer X) (isCommutingLayer_lowerAddLayer X)
    refine ⟨C1.append C10, by simp [C1, h10d], ?_⟩
    rw [LayeredCircuit.matrix_append, h10m, LayeredCircuit.matrix_single, matrix_lowerAddLayer,
      ← linearPermUnitary_mul]
    congr 1
    calc M' * lowerAddGL X = M * (lowerAddGL X * lowerAddGL X) := by simp [M', mul_assoc]
      _ = M := by rw [lowerAddGL_mul_self, mul_one]
  · match m with
    | 0 =>
      have hM1 : M = 1 := by apply Units.ext; ext i; exact Fin.elim0 i
      refine ⟨(LayeredCircuit.empty cnotGateSet 0).padEmpty 11, by simp, ?_⟩
      simp [hM1, linearPermUnitary_one]
    | 1 =>
      rcases gl_fin2_cnot_depth_three M with ⟨C3, h3d, h3m⟩
      refine ⟨C3.padEmpty 8, by simp [h3d], by simp [h3m]⟩
    | 2 =>
      let A' : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        fun i j => M.val (Fin.castAdd 2 i) (Fin.castAdd 2 j)
      let B' : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        fun i j => M.val (Fin.castAdd 2 i) (Fin.natAdd 2 j)
      let C' : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        fun i j => M.val (Fin.natAdd 2 i) (Fin.castAdd 2 j)
      let D' : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        fun i j => M.val (Fin.natAdd 2 i) (Fin.natAdd 2 j)
      have hM_eq : M.val = fromBlocksFin' A' B' C' D' :=
        (eq_fromBlocksFin M.val).trans (fromBlocksFin_eq_fromBlocksFin' _ _ _ _)
      have hM_unit : IsUnit (fromBlocksFin' A' B' C' D').det := by
        rw [← hM_eq]; exact (Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit
      rcases lem_invertible_upper_block A' B' C' D' hM_unit with ⟨X, hAX, hprod⟩
      let A : GL (Fin 2) (ZMod 2) := ((Matrix.isUnit_iff_isUnit_det _).mpr hAX).unit
      let M' : GL (Fin 4) (ZMod 2) := M * lowerAddGL X
      have hM'_blocks : M'.val = fromBlocksFin A.val B' (C' + D' * X) D' := by
        rw [fromBlocksFin_eq_fromBlocksFin']
        simp only [M', Units.val_mul, hM_eq, lowerAddGL_val, fromBlocksFin_eq_fromBlocksFin']
        exact hprod
      have hM'_unit : IsUnit (fromBlocksFin A.val B' (C' + D' * X) D').det := by
        rw [← hM'_blocks]; exact (Matrix.isUnit_iff_isUnit_det M'.val).mp M'.isUnit
      have hS_unit : IsUnit (D' + (C' + D' * X) * A.inv * B').det :=
        isUnit_schur_complement A B' (C' + D' * X) D' hM'_unit
      let S : GL (Fin 2) (ZMod 2) := ((Matrix.isUnit_iff_isUnit_det _).mpr hS_unit).unit
      rcases gl_fin2_cnot_depth_three A with ⟨CA, hAd, hAm⟩
      rcases gl_fin2_cnot_depth_three S with ⟨CS, hSd, hSm⟩
      rcases blockDiagGL_layeredCircuit A S CA CS hAd hSd hAm hSm with ⟨CAS, hASd, hASm⟩
      let cX := LayeredCircuit.single (lowerAddLayer X) (isCommutingLayer_lowerAddLayer X)
      let cU := LayeredCircuit.single (upperAddLayer (A.inv * B'))
        (isCommutingLayer_upperAddLayer _)
      let cL := LayeredCircuit.single (lowerAddLayer ((C' + D' * X) * A.inv))
        (isCommutingLayer_lowerAddLayer _)
      refine ⟨(((cX.append cU).append CAS).append cL).padEmpty 5, by simp [cX, cU, cL, hASd], ?_⟩
      simp only [LayeredCircuit.matrix_padEmpty, LayeredCircuit.matrix_append,
        LayeredCircuit.matrix_single, cX, cU, cL, matrix_lowerAddLayer, matrix_upperAddLayer,
        hASm, ← linearPermUnitary_mul]
      congr 1
      apply Units.ext
      have hschur : M' = lowerAddGL ((C' + D' * X) * A.inv) * blockDiagGL A S *
          upperAddGL (A.inv * B') := by
        apply Units.ext
        rw [hM'_blocks, lem_schur_zmod2 A B' (C' + D' * X) D']
        simp only [Units.val_mul, blockDiagGL_val, S]
        rfl
      have hMeq : lowerAddGL ((C' + D' * X) * A.inv) *
          (blockDiagGL A S * (upperAddGL (A.inv * B') * lowerAddGL X)) = M := by
        calc _ = (lowerAddGL ((C' + D' * X) * A.inv) * blockDiagGL A S *
              upperAddGL (A.inv * B')) * lowerAddGL X := by simp only [mul_assoc]
          _ = M' * lowerAddGL X := by rw [← hschur]
          _ = M * (lowerAddGL X * lowerAddGL X) := by simp only [M', mul_assoc]
          _ = M := by rw [lowerAddGL_mul_self, mul_one]
      rw [hMeq]
    | m + 3 => omega

end Papers.arxiv_2510_04921
