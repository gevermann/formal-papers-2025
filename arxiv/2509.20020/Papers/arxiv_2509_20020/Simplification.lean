module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Wenig, Paul G. Rump, Mark Blacher,
   Joachim Giesen, "The Syntax and Semantics of einsum", arXiv:2509.20020,
   https://arxiv.org/abs/2509.20020. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Nat
public import Papers.arxiv_2509_20020.Algebraic
public import Papers.arxiv_2509_20020.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup

/-!
# Auxiliary Simplification Lemmas and Delta (De)composition

This module formalizes the four auxiliary lemmas and the delta (de)composition corollary from
Section 7 (`sec:auxiliary`) of Maurice Wenig, Paul G. Rump, Mark Blacher, and Joachim Giesen,
*"The Syntax and Semantics of einsum"* (`arXiv:2509.20020`):

- **Lemma (Identity operation)** (`main.tex:805-818`, `lem:identityOp`): `einsum_identity_op`,
  plus the duplicate-index sharpness witness `einsum_identity_op_duplicate_ne` (`main.tex:819-821`).
- **Lemma (Neutral combination)** (`main.tex:823-841`, `lem:neutral_combination`):
  `einsum_neutral_combination_cons` and `einsum_neutral_combination`.
- **Lemma (Constant vectorization)** (`main.tex:844-863`, `lem:vectorization`):
  `einsum_const_vectorization`.
- **Lemma (Delta substitution)** (`main.tex:865-888`, `lem:delta_substitution`):
  `einsum_delta_substitution`.
- **Corollary (Delta (de)composition)** (`main.tex:890-895`): `delta_eq_einsum_onesVecs` and
  `delta_decomposition`.
-/

public section

namespace Papers.arxiv_2509_20020

private theorem eval_congr_eq' {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {e₁ e₂ : EinsumExpr σ R} (heq : e₁ = e₂) (h₁ : e₁.Valid) (h₂ : e₂.Valid) :
    e₁.eval h₁ = e₂.eval h₂ := by
  subst heq
  rfl

/-! ### Lemma (Identity Operation, `main.tex:805-821`, `lem:identityOp`) -/

/-- A single-operand expression `#(I → I; T)` is valid whenever `I` has length `T.shape.length`
and pairwise distinct index symbols. -/
theorem valid_identity_op {σ R : Type*} (T : Tensor R) (I : List σ)
    (hlen : I.length = T.shape.length) (hnodup : I.Nodup) :
    (EinsumExpr.mk [(I, T)] I).Valid where
  lengths_match := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hlen
    · simp at hp'
  axis_consistent := fun p₁ hp₁ p₂ hp₂ j₁ j₂ hsym => by
    rcases List.mem_cons.mp hp₁ with rfl | hp₁'
    · rcases List.mem_cons.mp hp₂ with rfl | hp₂'
      · have hj : j₁.1 = j₂.1 := (List.Nodup.getElem_inj_iff hnodup).mp hsym
        have hjj : j₁.cast hlen = j₂.cast hlen := Fin.ext hj
        exact congrArg (fun k : Fin T.shape.length => T.shape[k]) hjj
      · simp at hp₂'
    · simp at hp₁'
  out_subset := fun s hs => ⟨(I, T), List.mem_cons_self, hs⟩

/-- **Lemma (Identity operation)** (`main.tex:805-818`, `lem:identityOp`):
If `I` is an index string of length equal to the order of `T` with pairwise distinct index
symbols, then `#(I → I; T) = T`. -/
theorem einsum_identity_op {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (T : Tensor R) (I : List σ) (hlen : I.length = T.shape.length) (hnodup : I.Nodup) :
    (EinsumExpr.mk [(I, T)] I).eval (valid_identity_op T I hlen hnodup) = T := by
  let e : EinsumExpr σ R := ⟨[(I, T)], I⟩
  have he : e.Valid := valid_identity_op T I hlen hnodup
  have hshape : (e.eval he).shape = T.shape := by
    rw [e.eval_shape he]
    exact (he.hasAxisLen_axisLen (I, T) List.mem_cons_self).symm
  refine Tensor.ext hshape fun x y hxy => ?_
  have hS : ∀ s, s ∈ e.usedSymbols ↔ s ∈ I := by
    intro s
    simp only [EinsumExpr.mem_usedSymbols, e, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_left]
  let x₀ : Pos (I.map e.axisLen) := x
  change (e.eval he).entry x₀ = T.entry y
  rw [EinsumExpr.eval_entry]
  have hidx : ∀ s : e.usedSymbols, ∃ k : Fin I.length, I[k] = s.1 := by
    intro s
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((hS s.1).mp s.2)
    exact ⟨⟨k, hk⟩, hget⟩
  let xhat₀ : GlobalPos e.usedSymbols e.axisLen := fun s =>
    let k := (hidx s).choose
    have hk_eq : I[k] = s.1 := (hidx s).choose_spec
    have hk_map : k.1 < (I.map e.axisLen).length := by simpa only [List.length_map] using k.2
    have hdeq : (I.map e.axisLen)[k.1]'hk_map = e.axisLen s.1 := by
      rw [List.getElem_map]
      exact congrArg e.axisLen hk_eq
    Fin.cast hdeq (x₀ ⟨k.1, hk_map⟩)
  have hxhat₀_proj : proj xhat₀ I he.out_subset_usedSymbols = x₀ := by
    apply Pos.eq_of_val_eq
    intro k
    have hkI : k.1 < I.length := by simpa only [List.length_map] using k.2
    simp only [proj_val, xhat₀, Fin.val_cast]
    let s : e.usedSymbols := ⟨I[k.1], he.out_subset_usedSymbols _ (List.getElem_mem hkI)⟩
    have hspec : I[(hidx s).choose] = I[k.1] := (hidx s).choose_spec
    have hkeq : ((hidx s).choose : ℕ) = k.1 := (List.Nodup.getElem_inj_iff hnodup).mp hspec
    exact Pos.val_congr x₀ hkeq
  have hmem : xhat₀ ∈ Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols e.axisLen =>
      proj xhat I he.out_subset_usedSymbols = x₀) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hxhat₀_proj
  have huniq : ∀ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols e.axisLen =>
      proj xhat I he.out_subset_usedSymbols = x₀), xhat = xhat₀ := by
    intro xhat hxhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxhat
    funext s
    have hproj_eq : proj xhat I he.out_subset_usedSymbols =
        proj xhat₀ I he.out_subset_usedSymbols := hxhat.trans hxhat₀_proj.symm
    exact Fin.ext ((proj_eq_proj_iff xhat xhat₀ I _ _).mp hproj_eq s.1 ((hS s.1).mp s.2))
  have hfilt : Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols e.axisLen =>
      proj xhat I he.out_subset_usedSymbols = x₀) = {xhat₀} := by
    ext xhat
    simp only [Finset.mem_singleton]
    exact ⟨huniq xhat, fun h => h ▸ hmem⟩
  change (∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols e.axisLen =>
      proj xhat I he.out_subset_usedSymbols = x₀), _) = T.entry y
  rw [hfilt, Finset.sum_singleton]
  change ∏ i : Fin 1, _ = T.entry y
  rw [Fin.prod_univ_one]
  apply Tensor.entry_congr rfl
  intro k hk₁ hk₂
  simp only [Pos.cast_val]
  have hk_map : k < (I.map e.axisLen).length := by rw [← e.eval_shape he, hshape]; exact hk₂
  have hval := congrArg (fun p : Pos (I.map e.axisLen) => (p ⟨k, hk_map⟩ : ℕ)) hxhat₀_proj
  exact (Pos.val_congr (proj xhat₀ I _) rfl).trans (hval.trans (hxy k hk_map hk₂))

/-- Sharpness of `I.Nodup` in Lemma (Identity operation) (`main.tex:819-821`):
For `I = [0, 0]` and the `2 × 2` all-ones matrix `T`, `#([0, 0] → [0, 0]; T) ≠ T` because
off-diagonal positions `(0, 1)` have empty aggregation and evaluate to `0` instead of `1`. -/
theorem einsum_identity_op_duplicate_ne :
    ∃ (T : Tensor ℕ) (I : List ℕ) (h : (EinsumExpr.mk [(I, T)] I).Valid),
      (∀ d ∈ T.shape, 0 < d) ∧ (EinsumExpr.mk [(I, T)] I).eval h ≠ T := by
  let T : Tensor ℕ := Tensor.ones [2, 2]
  let I : List ℕ := [0, 0]
  let d : ℕ → ℕ := fun _ => 2
  have hd : HasAxisLen [(I, T)] d := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · rfl
    · simp at hp'
  have h : (EinsumExpr.mk [(I, T)] I).Valid :=
    EinsumExpr.Valid.of_hasAxisLen hd (fun s hs => ⟨(I, T), List.mem_cons_self, hs⟩)
  refine ⟨T, I, h, by decide, fun heq => ?_⟩
  let e : EinsumExpr ℕ ℕ := ⟨[(I, T)], I⟩
  have hshape : (e.eval h).shape = [2, 2] := e.eval_shape_of_hasAxisLen h hd
  let pos01 : Pos [2, 2] := fun k =>
    match k with
    | ⟨0, _⟩ => ⟨0, Nat.zero_lt_two⟩
    | ⟨1, _⟩ => ⟨1, Nat.one_lt_two⟩
  have hval := Tensor.entry_congr heq (x := Pos.cast hshape.symm pos01) (y := pos01)
    (fun k _ _ => by simp only [Pos.cast_val]; exact Pos.val_congr pos01 rfl)
  have hent : (e.eval h).entry (Pos.cast hshape.symm pos01) =
      (e.evalWith d hd h.out_subset_usedSymbols).entry pos01 :=
    Tensor.entry_congr (e.eval_eq_evalWith h hd)
      (fun k _ _ => by simp only [Pos.cast_val]; exact Pos.val_congr pos01 rfl)
  have hzero : (e.evalWith d hd h.out_subset_usedSymbols).entry pos01 = 0 := by
    rw [EinsumExpr.evalWith_entry]
    refine Finset.sum_eq_zero fun xhat hxhat => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxhat
    have h0 := congrArg (fun p : Pos [2, 2] => (p ⟨0, Nat.zero_lt_two⟩ : ℕ)) hxhat
    have h1 := congrArg (fun p : Pos [2, 2] => (p ⟨1, Nat.one_lt_two⟩ : ℕ)) hxhat
    simp only [proj_val, pos01] at h0 h1
    have h0m : 0 ∈ e.usedSymbols := EinsumExpr.mem_usedSymbols.mpr ⟨(I, T), List.mem_cons_self,
      by simp [I]⟩
    have hv0 : (xhat ⟨0, h0m⟩ : ℕ) = 0 := (GlobalPos.val_congr xhat rfl).trans h0
    have hv1 : (xhat ⟨0, h0m⟩ : ℕ) = 1 := (GlobalPos.val_congr xhat rfl).trans h1
    omega
  have hone : T.entry pos01 = 1 := rfl
  change (e.eval h).entry (Pos.cast hshape.symm pos01) = T.entry pos01 at hval
  rw [hent, hzero, hone] at hval
  exact Nat.zero_ne_one hval

/-! ### Lemma (Neutral Combination, `main.tex:823-841`, `lem:neutral_combination`) -/

/-- General multi-operand neutral combination: prepending an all-ones tensor `(J, 1_J)` whose
symbols satisfy `σ(J) ⊆ e.usedSymbols` preserves syntactic validity. -/
theorem valid_neutral_combination_cons {σ R : Type*} [DecidableEq σ] [One R]
    (e : EinsumExpr σ R) (he : e.Valid) (J : List σ) :
    (EinsumExpr.mk ((J, Tensor.ones (R := R) (J.map e.axisLen)) :: e.inputs) e.outIdx).Valid := by
  refine EinsumExpr.Valid.of_hasAxisLen (d := e.axisLen) ?_ ?_
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · rfl
    · exact he.hasAxisLen_axisLen p hp'
  · intro s hs
    obtain ⟨p, hp, hsp⟩ := he.out_subset s hs
    exact ⟨p, List.mem_cons_of_mem _ hp, hsp⟩

/-- General multi-operand neutral combination: prepending an all-ones tensor `(J, 1_J)` with
`σ(J) ⊆ e.usedSymbols` leaves the semantics of `e` unchanged. -/
theorem einsum_neutral_combination_cons {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (e : EinsumExpr σ R) (he : e.Valid) (J : List σ) (hJ : ∀ s ∈ J, s ∈ e.usedSymbols) :
    (EinsumExpr.mk ((J, Tensor.ones (R := R) (J.map e.axisLen)) :: e.inputs) e.outIdx).eval
        (valid_neutral_combination_cons e he J) = e.eval he := by
  classical
  let e' : EinsumExpr σ R := ⟨(J, Tensor.ones (R := R) (J.map e.axisLen)) :: e.inputs, e.outIdx⟩
  have he' : e'.Valid := valid_neutral_combination_cons e he J
  have hd' : HasAxisLen e'.inputs e.axisLen := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · rfl
    · exact he.hasAxisLen_axisLen p hp'
  have hS : e'.usedSymbols = e.usedSymbols := by
    ext s
    simp only [EinsumExpr.mem_usedSymbols, e', List.mem_cons, exists_eq_or_imp]
    exact ⟨fun h => h.elim (fun hsJ => EinsumExpr.mem_usedSymbols.mp (hJ s hsJ)) id, Or.inr⟩
  rw [e'.eval_eq_evalWith he' hd']
  refine Tensor.ext (by rfl) fun x y hxy => ?_
  let x₀ : Pos (e.outIdx.map e.axisLen) := x
  let y₀ : Pos (e.outIdx.map e.axisLen) := y
  have hxy_eq : x₀ = y₀ := Pos.eq_of_val_eq fun k => hxy k.1 k.2 k.2
  change (∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos e'.usedSymbols e.axisLen =>
        proj xhat e.outIdx he'.out_subset_usedSymbols = x₀), _) =
      ∑ yhat ∈ Finset.univ.filter (fun yhat : GlobalPos e.usedSymbols e.axisLen =>
        proj yhat e.outIdx he.out_subset_usedSymbols = y₀), _
  rw [← hxy_eq]
  refine Finset.sum_bij
    (fun xhat _ => fun s : e.usedSymbols => xhat ⟨s.1, (by rw [hS]; exact s.2)⟩) ?_ ?_ ?_ ?_
  · intro xhat hxhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxhat ⊢
    apply Pos.eq_of_val_eq
    intro k
    have h := congrArg (fun p : Pos (e.outIdx.map e.axisLen) => (p k : ℕ)) hxhat
    exact (GlobalPos.val_congr xhat rfl).trans h
  · intro x₁ _ x₂ _ h
    funext s
    have hv := congrArg Fin.val (congrFun h ⟨s.1, (by rw [← hS]; exact s.2)⟩)
    exact Fin.ext ((GlobalPos.val_congr x₁ rfl).trans (hv.trans (GlobalPos.val_congr x₂ rfl)))
  · intro yhat hyhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyhat
    refine ⟨fun s => yhat ⟨s.1, (by rw [← hS]; exact s.2)⟩, ?_,
      funext fun s => Fin.ext (GlobalPos.val_congr yhat rfl)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply Pos.eq_of_val_eq
    intro k
    have h := congrArg (fun p : Pos (e.outIdx.map e.axisLen) => (p k : ℕ)) hyhat
    exact (GlobalPos.val_congr yhat rfl).trans h
  · intro xhat _
    change ∏ i : Fin (e.inputs.length + 1), _ = _
    rw [Fin.prod_univ_succ]
    have hone : (Tensor.ones (R := R) (J.map e.axisLen)).entry
        (Pos.cast (hd' _ List.mem_cons_self).symm
          (proj xhat J (fun _ hs => e'.mem_usedSymbols_of_getElem ⟨0, by simp [e']⟩ hs))) = 1 :=
      rfl
    calc _ * _ = 1 * _ := congrArg (· * _) hone
      _ = _ := by
        rw [one_mul]
        refine Finset.prod_congr rfl fun i _ => ?_
        apply Tensor.entry_congr rfl
        intro k _ _
        simp only [Pos.cast_val, proj_val]
        exact GlobalPos.val_congr xhat rfl

/-- **Lemma (Neutral combination)** (`main.tex:823-841`, `lem:neutral_combination`):
For any tensor `T` and index strings `I, J` with `σ(J) ⊆ σ(I)`,
`#(I, J → I; T, 1_J) = #(I → I; T)`. -/
theorem einsum_neutral_combination {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (T : Tensor R) (I J : List σ)
    (hI : (EinsumExpr.mk [(I, T)] I).Valid) (hJ : ∀ s ∈ J, s ∈ I) :
    let d := (EinsumExpr.mk [(I, T)] I).axisLen
    let e₂ : EinsumExpr σ R := ⟨[(I, T), (J, Tensor.ones (R := R) (J.map d))], I⟩
    ∃ h₂ : e₂.Valid, e₂.eval h₂ = (EinsumExpr.mk [(I, T)] I).eval hI := by
  let e₁ : EinsumExpr σ R := ⟨[(I, T)], I⟩
  let d := e₁.axisLen
  have hJ' : ∀ s ∈ J, s ∈ e₁.usedSymbols := fun s hs =>
    EinsumExpr.mem_usedSymbols.mpr ⟨(I, T), List.mem_cons_self, hJ s hs⟩
  have hcons := valid_neutral_combination_cons e₁ hI J
  let e₂ : EinsumExpr σ R := ⟨[(I, T), (J, Tensor.ones (R := R) (J.map d))], I⟩
  have h₂ : e₂.Valid := by
    refine EinsumExpr.Valid.of_hasAxisLen (d := d) ?_ ?_
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hI.hasAxisLen_axisLen (I, T) List.mem_cons_self
      · rcases List.mem_cons.mp hp' with rfl | hp''
        · rfl
        · simp at hp''
    · intro s hs
      exact ⟨(I, T), List.mem_cons_self, hs⟩
  refine ⟨h₂, ?_⟩
  have hsw := einsum_perm
    (e₁ := e₂)
    (e₂ := ⟨(J, Tensor.ones (R := R) (J.map d)) :: e₁.inputs, I⟩)
    (List.Perm.swap (J, Tensor.ones (R := R) (J.map d)) (I, T) []) rfl h₂ hcons
  exact hsw.trans (einsum_neutral_combination_cons e₁ hI J hJ')

/-! ### Lemma (Constant Vectorization, `main.tex:844-863`, `lem:vectorization`) -/

/-- Validity of the vectorized representation `#(λ, i₁, ..., iₒ → I; c, 1₁, ..., 1ₒ)`. -/
theorem valid_const_vectorization {σ R : Type*} [DecidableEq σ] [One R]
    (c : R) (shape : List ℕ) (I : List σ) :
    let d := (EinsumExpr.mk [(I, Tensor.const shape c)] I).axisLen
    (EinsumExpr.mk (([], Tensor.scalar c) :: I.map (fun s => ([s], Tensor.onesVec (d s))))
      I).Valid := by
  let eC : EinsumExpr σ R := ⟨[(I, Tensor.const shape c)], I⟩
  refine EinsumExpr.Valid.of_hasAxisLen (d := eC.axisLen) ?_ ?_
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · rfl
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp'
      rfl
  · intro s hs
    exact ⟨([s], Tensor.onesVec (eC.axisLen s)),
      List.mem_cons_of_mem _ (List.mem_map_of_mem hs), by simp⟩

/-- **Lemma (Constant vectorization)** (`main.tex:844-863`, `lem:vectorization`):
For any constant tensor `C` with entry `c` everywhere and any index string `I = (i₁, ..., iₒ)`
of matching order (possibly with duplicate symbols),
`#(λ, i₁, ..., iₒ → I; c, 1₁, ..., 1ₒ) = #(I → I; C)`. -/
theorem einsum_const_vectorization {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (c : R) (shape : List ℕ) (I : List σ)
    (hC : (EinsumExpr.mk [(I, Tensor.const shape c)] I).Valid) :
    let d := (EinsumExpr.mk [(I, Tensor.const shape c)] I).axisLen
    (EinsumExpr.mk (([], Tensor.scalar c) :: I.map (fun s => ([s], Tensor.onesVec (d s))))
        I).eval (valid_const_vectorization c shape I) =
      (EinsumExpr.mk [(I, Tensor.const shape c)] I).eval hC := by
  classical
  dsimp only
  let eC : EinsumExpr σ R := ⟨[(I, Tensor.const shape c)], I⟩
  let d := eC.axisLen
  let eV : EinsumExpr σ R :=
    ⟨([], Tensor.scalar c) :: I.map (fun s => ([s], Tensor.onesVec (d s))), I⟩
  have hV : eV.Valid := valid_const_vectorization c shape I
  have hdV : HasAxisLen eV.inputs d := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · rfl
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp'
      rfl
  have hS : eV.usedSymbols = eC.usedSymbols := by
    ext s
    simp only [EinsumExpr.mem_usedSymbols, eV, eC, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro (h | ⟨_, ⟨t, ht, rfl⟩, hs⟩)
      · simp at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        exact hs ▸ ht
    · intro hs
      exact Or.inr ⟨([s], Tensor.onesVec (d s)), ⟨s, hs, rfl⟩, by simp⟩
  rw [eV.eval_eq_evalWith hV hdV]
  refine Tensor.ext (by rfl) fun x y hxy => ?_
  let x₀ : Pos (I.map d) := x
  let y₀ : Pos (I.map d) := y
  have hxy_eq : x₀ = y₀ := Pos.eq_of_val_eq fun k => hxy k.1 k.2 k.2
  change (∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos eV.usedSymbols d =>
        proj xhat I hV.out_subset_usedSymbols = x₀), _) =
      ∑ yhat ∈ Finset.univ.filter (fun yhat : GlobalPos eC.usedSymbols d =>
        proj yhat I hC.out_subset_usedSymbols = y₀), _
  rw [← hxy_eq]
  refine Finset.sum_bij
    (fun xhat _ => fun s : eC.usedSymbols => xhat ⟨s.1, (by rw [hS]; exact s.2)⟩) ?_ ?_ ?_ ?_
  · intro xhat hxhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxhat ⊢
    apply Pos.eq_of_val_eq
    intro k
    have h := congrArg (fun p : Pos (I.map d) => (p k : ℕ)) hxhat
    exact (GlobalPos.val_congr xhat rfl).trans h
  · intro x₁ _ x₂ _ h
    funext s
    have hv := congrArg Fin.val (congrFun h ⟨s.1, (by rw [← hS]; exact s.2)⟩)
    exact Fin.ext ((GlobalPos.val_congr x₁ rfl).trans (hv.trans (GlobalPos.val_congr x₂ rfl)))
  · intro yhat hyhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyhat
    refine ⟨fun s => yhat ⟨s.1, (by rw [← hS]; exact s.2)⟩, ?_,
      funext fun s => Fin.ext (GlobalPos.val_congr yhat rfl)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply Pos.eq_of_val_eq
    intro k
    have h := congrArg (fun p : Pos (I.map d) => (p k : ℕ)) hyhat
    exact (GlobalPos.val_congr yhat rfl).trans h
  · intro xhat _
    change (∏ i : Fin ((I.map (fun s => ([s], Tensor.onesVec (d s)))).length + 1), (_ : R)) =
      ∏ i : Fin 1, (_ : R)
    rw [Fin.prod_univ_succ, Fin.prod_univ_one]
    have hones : ∏ i : Fin (I.map (fun s => ([s], Tensor.onesVec (d s)))).length,
        (eV.inputs[i.succ]).2.entry
          (Pos.cast (hdV _ (List.getElem_mem i.succ.2)).symm
            (proj xhat (eV.inputs[i.succ]).1
              (fun _ hs => eV.mem_usedSymbols_of_getElem i.succ hs))) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      have hiI : i.1 < I.length := by simpa only [List.length_map] using i.2
      have hpair : eV.inputs[i.succ] = ([I[i.1]'hiI], Tensor.onesVec (d (I[i.1]'hiI))) := by
        change (I.map (fun s => ([s], Tensor.onesVec (d s))))[i.1] = _
        rw [List.getElem_map]
      have hT : (eV.inputs[i.succ]).2 = Tensor.onesVec (d (I[i.1]'hiI)) := congrArg Prod.snd hpair
      have hent : (eV.inputs[i.succ]).2.entry
            (Pos.cast (hdV _ (List.getElem_mem i.succ.2)).symm
              (proj xhat (eV.inputs[i.succ]).1
                (fun _ hs => eV.mem_usedSymbols_of_getElem i.succ hs))) =
          (Tensor.onesVec (R := R) (d (I[i.1]'hiI))).entry
            (Pos.cast (congrArg Tensor.shape hT) (Pos.cast (hdV _ (List.getElem_mem i.succ.2)).symm
              (proj xhat (eV.inputs[i.succ]).1
                (fun _ hs => eV.mem_usedSymbols_of_getElem i.succ hs)))) :=
        Tensor.entry_congr hT fun k _ _ => by simp only [Pos.cast_val]
      exact hent.trans rfl
    have hhead : (eV.inputs[(⟨0, by simp [eV]⟩ : Fin eV.inputs.length)]).2.entry
        (Pos.cast (hdV _ (List.getElem_mem _)).symm
          (proj xhat (eV.inputs[(⟨0, by simp [eV]⟩ : Fin eV.inputs.length)]).1
            (fun _ hs => eV.mem_usedSymbols_of_getElem ⟨0, by simp [eV]⟩ hs))) = c := rfl
    have hrhs : (eC.inputs[(⟨0, by simp [eC]⟩ : Fin eC.inputs.length)]).2.entry
        (Pos.cast (hC.hasAxisLen_axisLen _ (List.getElem_mem _)).symm
          (proj (fun s : eC.usedSymbols => xhat ⟨s.1, (by rw [hS]; exact s.2)⟩)
            (eC.inputs[(⟨0, by simp [eC]⟩ : Fin eC.inputs.length)]).1
            (fun _ hs => eC.mem_usedSymbols_of_getElem ⟨0, by simp [eC]⟩ hs))) = c := rfl
    calc _ * _ = c * 1 := congrArg₂ (· * ·) hhead hones
      _ = c := mul_one c
      _ = _ := hrhs.symm

/-! ### Lemma (Delta Substitution, `main.tex:865-888`, `lem:delta_substitution`) -/

/-- Validity of `#(I → II; 1_o)` when `I` has length `dims.length` and pairwise distinct symbols. -/
theorem valid_delta_substitution {σ R : Type*} [One R]
    (dims : List ℕ) (I : List σ) (hlen : I.length = dims.length) (hnodup : I.Nodup) :
    (EinsumExpr.mk [(I, Tensor.ones (R := R) dims)] (I ++ I)).Valid where
  lengths_match := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hlen
    · simp at hp'
  axis_consistent := fun p₁ hp₁ p₂ hp₂ j₁ j₂ hsym => by
    rcases List.mem_cons.mp hp₁ with rfl | hp₁'
    · rcases List.mem_cons.mp hp₂ with rfl | hp₂'
      · have hj : j₁.1 = j₂.1 := (List.Nodup.getElem_inj_iff hnodup).mp hsym
        have hjj : j₁.cast hlen = j₂.cast hlen := Fin.ext hj
        exact congrArg (fun k : Fin dims.length => dims[k]) hjj
      · simp at hp₂'
    · simp at hp₁'
  out_subset := fun s hs =>
    ⟨(I, Tensor.ones dims), List.mem_cons_self, by simpa using hs⟩

/-- **Lemma (Delta substitution)** (`main.tex:865-888`, `lem:delta_substitution`):
For any `dims = [d₁, ..., dₒ]` and any index string `I` of length `o` with pairwise distinct
symbols, `#(I → II; 1_o) = δ_o`. -/
theorem einsum_delta_substitution {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (dims : List ℕ) (I : List σ) (hlen : I.length = dims.length) (hnodup : I.Nodup) :
    (EinsumExpr.mk [(I, Tensor.ones (R := R) dims)] (I ++ I)).eval
        (valid_delta_substitution dims I hlen hnodup) = Tensor.delta dims := by
  let e : EinsumExpr σ R := ⟨[(I, Tensor.ones (R := R) dims)], I ++ I⟩
  have he : e.Valid := valid_delta_substitution dims I hlen hnodup
  have hI_map : I.map e.axisLen = dims :=
    (he.hasAxisLen_axisLen (I, Tensor.ones dims) List.mem_cons_self).symm
  have hshape : (e.eval he).shape = (Tensor.delta (R := R) dims).shape := by
    rw [e.eval_shape he, Tensor.delta_shape]
    simp only [e, List.map_append, hI_map]
  refine Tensor.ext hshape fun x y hxy => ?_
  have hS : ∀ s, s ∈ e.usedSymbols ↔ s ∈ I := by
    intro s
    simp only [EinsumExpr.mem_usedSymbols, e, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_left]
  have hshape_map : (I ++ I).map e.axisLen = dims ++ dims := by
    simpa only [e.eval_shape he, Tensor.delta_shape] using hshape
  let x₀ : Pos ((I ++ I).map e.axisLen) := x
  let y₀ : Pos (dims ++ dims) := y
  change (∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols e.axisLen =>
        proj xhat (I ++ I) he.out_subset_usedSymbols = x₀), _) =
      if Pos.fstHalf (s₁ := dims) (s₂ := dims) y₀ = Pos.sndHalf (s₁ := dims) (s₂ := dims) y₀
      then 1 else 0
  by_cases hdiag : Pos.fstHalf (s₁ := dims) (s₂ := dims) y₀ =
      Pos.sndHalf (s₁ := dims) (s₂ := dims) y₀
  · simp only [hdiag, ↓reduceIte]
    have hidx : ∀ s : e.usedSymbols, ∃ k : Fin I.length, I[k] = s.1 := by
      intro s
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((hS s.1).mp s.2)
      exact ⟨⟨k, hk⟩, hget⟩
    let xhat₀ : GlobalPos e.usedSymbols e.axisLen := fun s =>
      let k := (hidx s).choose
      have hk_eq : I[k] = s.1 := (hidx s).choose_spec
      have hk_d : k.1 < dims.length := hlen ▸ k.2
      have hdeq : dims[k.1]'hk_d = e.axisLen s.1 := by
        have h1 := congrArg (fun l : List ℕ => l.getD k.1 0) hI_map
        have h2 : dims[k.1]'hk_d = e.axisLen I[k] := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, k.2, hk_d] using h1.symm
        rw [h2, hk_eq]
      Fin.cast hdeq (Pos.fstHalf (s₁ := dims) (s₂ := dims) y₀ ⟨k.1, hk_d⟩)
    have hxhat₀_proj : proj xhat₀ (I ++ I) he.out_subset_usedSymbols = x₀ := by
      apply Pos.eq_of_val_eq
      intro k
      have hk_len : k.1 < (I ++ I).length := by simpa only [List.length_map] using k.2
      have hk_y : k.1 < (dims ++ dims).length := by rw [← hshape_map]; exact k.2
      simp only [proj_val, xhat₀, Fin.val_cast]
      by_cases hlt : k.1 < I.length
      · have hget : (I ++ I)[k.1]'hk_len = I[k.1]'hlt := List.getElem_append_left hlt
        let s : e.usedSymbols := ⟨(I ++ I)[k.1]'hk_len,
          he.out_subset_usedSymbols _ (List.getElem_mem hk_len)⟩
        have hkeq : ((hidx s).choose : ℕ) = k.1 :=
          (List.Nodup.getElem_inj_iff hnodup).mp ((hidx s).choose_spec.trans hget)
        have h1 : (Pos.fstHalf (s₁ := dims) (s₂ := dims) y₀
              ⟨((hidx s).choose : ℕ), hlen ▸ (hidx s).choose.2⟩ : ℕ) =
            (y₀ ⟨k.1, hk_y⟩ : ℕ) := by
          simp only [Pos.fstHalf_val]
          exact Pos.val_congr y₀ hkeq
        exact h1.trans (hxy k.1 k.2 hk_y).symm
      · have hle : I.length ≤ k.1 := Nat.le_of_not_lt hlt
        have hsub : k.1 - I.length < I.length := by
          simp only [List.length_append] at hk_len; omega
        have hget : (I ++ I)[k.1]'hk_len = I[k.1 - I.length]'hsub := List.getElem_append_right hle
        let s : e.usedSymbols := ⟨(I ++ I)[k.1]'hk_len,
          he.out_subset_usedSymbols _ (List.getElem_mem hk_len)⟩
        have hkeq : ((hidx s).choose : ℕ) = k.1 - I.length :=
          (List.Nodup.getElem_inj_iff hnodup).mp ((hidx s).choose_spec.trans hget)
        have hsub_d : k.1 - I.length < dims.length := hlen ▸ hsub
        have h1 : (Pos.fstHalf (s₁ := dims) (s₂ := dims) y₀
              ⟨((hidx s).choose : ℕ), hlen ▸ (hidx s).choose.2⟩ : ℕ) =
            (Pos.sndHalf (s₁ := dims) (s₂ := dims) y₀ ⟨k.1 - I.length, hsub_d⟩ : ℕ) := by
          rw [← hdiag]
          exact Pos.val_congr (Pos.fstHalf (s₁ := dims) (s₂ := dims) y₀) hkeq
        have h2 : (Pos.sndHalf (s₁ := dims) (s₂ := dims) y₀ ⟨k.1 - I.length, hsub_d⟩ : ℕ) =
            (y₀ ⟨k.1, hk_y⟩ : ℕ) := by
          simp only [Pos.sndHalf_val]
          exact Pos.val_congr y₀ (by dsimp only; omega)
        exact h1.trans (h2.trans (hxy k.1 k.2 hk_y).symm)
    have hmem : xhat₀ ∈ Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols e.axisLen =>
        proj xhat (I ++ I) he.out_subset_usedSymbols = x₀) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hxhat₀_proj
    have huniq : ∀ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols e.axisLen =>
        proj xhat (I ++ I) he.out_subset_usedSymbols = x₀), xhat = xhat₀ := by
      intro xhat hxhat
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxhat
      funext s
      have hproj_eq := hxhat.trans hxhat₀_proj.symm
      exact Fin.ext ((proj_eq_proj_iff xhat xhat₀ (I ++ I) _ _).mp hproj_eq s.1
        (List.mem_append_left _ ((hS s.1).mp s.2)))
    have hfilt : Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols e.axisLen =>
        proj xhat (I ++ I) he.out_subset_usedSymbols = x₀) = {xhat₀} := by
      ext xhat
      simp only [Finset.mem_singleton]
      exact ⟨huniq xhat, fun h => h ▸ hmem⟩
    rw [hfilt, Finset.sum_singleton]
    change ∏ i : Fin 1, _ = 1
    rw [Fin.prod_univ_one]
    rfl
  · simp only [hdiag, ↓reduceIte]
    refine Finset.sum_eq_zero fun xhat hxhat => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxhat
    exfalso
    apply hdiag
    apply Pos.eq_of_val_eq
    intro k
    have hkI : k.1 < I.length := hlen.symm ▸ k.2
    have hk₁_y : k.1 < (dims ++ dims).length := by simp only [List.length_append]; omega
    have hk₂_y : dims.length + k.1 < (dims ++ dims).length := by
      simp only [List.length_append]; omega
    have hk₁_x : k.1 < ((I ++ I).map e.axisLen).length := by rw [hshape_map]; exact hk₁_y
    have hk₂_x : dims.length + k.1 < ((I ++ I).map e.axisLen).length := by
      rw [hshape_map]; exact hk₂_y
    have h1 := congrArg (fun p : Pos ((I ++ I).map e.axisLen) => (p ⟨k.1, hk₁_x⟩ : ℕ)) hxhat
    have h2 := congrArg (fun p : Pos ((I ++ I).map e.axisLen) =>
      (p ⟨dims.length + k.1, hk₂_x⟩ : ℕ)) hxhat
    simp only [proj_val] at h1 h2
    have hsym1 : (I ++ I)[k.1]'(by simp only [List.length_append]; omega) = I[k.1]'hkI :=
      List.getElem_append_left hkI
    have hsym2 : (I ++ I)[dims.length + k.1]'(by simp only [List.length_append]; omega) =
        I[k.1]'hkI := by
      rw [List.getElem_append_right (by omega)]
      have hidx_eq : (⟨dims.length + k.1 - I.length, by omega⟩ : Fin I.length) = ⟨k.1, hkI⟩ :=
        Fin.ext (by dsimp only; omega)
      exact congrArg (fun j : Fin I.length => I[j]) hidx_eq
    have hval_eq : (x₀ ⟨k.1, hk₁_x⟩ : ℕ) = (x₀ ⟨dims.length + k.1, hk₂_x⟩ : ℕ) :=
      h1.symm.trans ((GlobalPos.val_congr xhat (hsym1.trans hsym2.symm)).trans h2)
    simp only [Pos.fstHalf_val, Pos.sndHalf_val]
    exact (hxy k.1 hk₁_x hk₁_y).symm.trans (hval_eq.trans (hxy (dims.length + k.1) hk₂_x hk₂_y))

/-! ### Corollary (Delta (De)composition, `main.tex:890-895`) -/

/-- Intermediate form of Corollary (Delta (de)composition): combining Lemma (Constant vectorization)
and Lemma (Delta substitution) expresses `δ_o` as `#(i₁, ..., iₒ → II; 1₁, ..., 1ₒ)`. -/
theorem delta_eq_einsum_onesVecs {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (dims : List ℕ) (I : List σ)
    (hlen : I.length = dims.length) (hnodup : I.Nodup) :
    let inputs := List.ofFn (fun k : Fin dims.length =>
      ([I[k.cast hlen.symm]], Tensor.onesVec (R := R) dims[k]))
    ∃ hValid : (EinsumExpr.mk inputs (I ++ I)).Valid,
      (EinsumExpr.mk inputs (I ++ I)).eval hValid = Tensor.delta dims := by
  let eSub : EinsumExpr σ R := ⟨[(I, Tensor.ones (R := R) dims)], I ++ I⟩
  have hSub : eSub.Valid := valid_delta_substitution dims I hlen hnodup
  let eId : EinsumExpr σ R := ⟨[(I, Tensor.ones (R := R) dims)], I⟩
  have hId : eId.Valid := valid_identity_op (Tensor.ones dims) I hlen hnodup
  have hI_map : I.map eId.axisLen = dims :=
    (hId.hasAxisLen_axisLen (I, Tensor.ones dims) List.mem_cons_self).symm
  have hId_eq : eId.eval hId = Tensor.ones dims :=
    einsum_identity_op (Tensor.ones dims) I hlen hnodup
  have hVec := einsum_const_vectorization (1 : R) dims I hId
  let vecInputs : List (List σ × Tensor R) :=
    I.map (fun s => ([s], Tensor.onesVec (R := R) (eId.axisLen s)))
  have hvec_eq : vecInputs =
      List.ofFn (fun k : Fin dims.length =>
        ([I[k.cast hlen.symm]], Tensor.onesVec (R := R) dims[k])) := by
    apply List.ext_getElem
    · simp [vecInputs, hlen]
    · intro k hk₁ hk₂
      simp only [vecInputs, List.getElem_map, List.getElem_ofFn]
      have hkI : k < I.length := hlen.symm ▸ (by simpa using hk₂)
      have hdk : eId.axisLen I[k] = dims[k]'(by simpa using hk₂) := by
        have h1 := congrArg (fun l : List ℕ => l.getD k 0) hI_map
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hkI,
          (show k < dims.length by simpa using hk₂)] using h1
      simp only [hdk]
      rfl
  have hVecDrop_valid : (EinsumExpr.mk vecInputs I).Valid := by
    refine EinsumExpr.Valid.of_hasAxisLen (d := eId.axisLen) ?_ ?_
    · intro p hp
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
      rfl
    · intro s hs
      exact ⟨([s], Tensor.onesVec (eId.axisLen s)), List.mem_map_of_mem hs, by simp⟩
  have hVecDrop_eq : (EinsumExpr.mk vecInputs I).eval hVecDrop_valid = Tensor.ones dims := by
    have hneut := einsum_neutral_combination_cons (EinsumExpr.mk vecInputs I) hVecDrop_valid []
      (fun _ hs => by simp at hs)
    have hV1 : (EinsumExpr.mk (([], Tensor.scalar (1 : R)) :: vecInputs) I).eval
        (valid_const_vectorization (1 : R) dims I) =
        (EinsumExpr.mk vecInputs I).eval hVecDrop_valid := by
      have hsame :
          (EinsumExpr.mk (([], Tensor.scalar (1 : R)) :: vecInputs) I) =
          (EinsumExpr.mk (([], Tensor.ones (R := R)
            ([].map (EinsumExpr.mk vecInputs I).axisLen)) :: vecInputs) I) := rfl
      exact (eval_congr_eq' hsame _ _).trans hneut
    exact hV1.symm.trans (hVec.trans hId_eq)
  have hNestV :
      (EinsumExpr.mk [(I, (EinsumExpr.mk vecInputs I).eval hVecDrop_valid)] (I ++ I)).Valid := by
    rw [hVecDrop_eq]
    exact hSub
  have hDenest := restricted_nesting_denesting vecInputs [] I (I ++ I) hVecDrop_valid hNestV
    (fun _ _ h => by simp at h)
  have hDenestValid : (EinsumExpr.mk (vecInputs ++ []) (I ++ I)).Valid :=
    valid_restricted_denest vecInputs [] I (I ++ I) hVecDrop_valid hNestV
      (fun _ _ h => by simp at h)
  have hFinalValid : (EinsumExpr.mk (List.ofFn (fun k : Fin dims.length =>
      ([I[k.cast hlen.symm]], Tensor.onesVec (R := R) dims[k]))) (I ++ I)).Valid := by
    rw [← hvec_eq]
    simpa only [List.append_nil] using hDenestValid
  refine ⟨hFinalValid, ?_⟩
  have h1 : (EinsumExpr.mk (List.ofFn (fun k : Fin dims.length =>
      ([I[k.cast hlen.symm]], Tensor.onesVec (R := R) dims[k]))) (I ++ I)).eval hFinalValid =
      (EinsumExpr.mk (vecInputs ++ []) (I ++ I)).eval hDenestValid :=
    eval_congr_eq' (by simp only [List.append_nil, hvec_eq]) _ _
  have h2 : (EinsumExpr.mk [(I, (EinsumExpr.mk vecInputs I).eval hVecDrop_valid)] (I ++ I)).eval
      hNestV = eSub.eval hSub :=
    eval_congr_eq' (by simp only [eSub, hVecDrop_eq]) _ _
  exact h1.trans (hDenest.symm.trans (h2.trans (einsum_delta_substitution dims I hlen hnodup)))

/-- **Corollary (Delta (de)composition)** (`main.tex:890-895`):
Any delta tensor `δ_o` of shape `dims ++ dims` can be constructed from `o` unit matrices `δ₁`
via `#(i₁ j₁, ..., iₒ jₒ → i₁ ... iₒ j₁ ... jₒ; δ₁^{(d₁)}, ..., δ₁^{(dₒ)}) = δ_o`. -/
theorem delta_decomposition {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (dims : List ℕ) (I J : List σ)
    (hI : I.length = dims.length) (hJ : J.length = dims.length)
    (hnodup : (I ++ J).Nodup) :
    let inputs := List.ofFn (fun k : Fin dims.length =>
      ([I[k.cast hI.symm], J[k.cast hJ.symm]], Tensor.unitMatrix (R := R) dims[k]))
    ∃ hValid : (EinsumExpr.mk inputs (I ++ J)).Valid,
      (EinsumExpr.mk inputs (I ++ J)).eval hValid = Tensor.delta dims := by
  let inputs := List.ofFn (fun k : Fin dims.length =>
    ([I[k.cast hI.symm], J[k.cast hJ.symm]], Tensor.unitMatrix (R := R) dims[k]))
  let e : EinsumExpr σ R := ⟨inputs, I ++ J⟩
  have hI_nodup : I.Nodup := (List.nodup_append.mp hnodup).1
  have hJ_nodup : J.Nodup := (List.nodup_append.mp hnodup).2.1
  have hIJ_disj : ∀ s ∈ I, s ∉ J := fun s hsI hsJ =>
    (List.nodup_append.mp hnodup).2.2 s hsI s hsJ rfl
  classical
  let d : σ → ℕ := fun s =>
    if h1 : ∃ k : Fin dims.length, I[k.cast hI.symm] = s then dims[h1.choose]
    else if h2 : ∃ k : Fin dims.length, J[k.cast hJ.symm] = s then dims[h2.choose]
    else 0
  have hd_I : ∀ k : Fin dims.length, d I[k.cast hI.symm] = dims[k] := by
    intro k
    have h1 : ∃ j : Fin dims.length, I[j.cast hI.symm] = I[k.cast hI.symm] := ⟨k, rfl⟩
    simp only [d, h1, ↓reduceDIte]
    have hkeq : h1.choose.1 = k.1 := (List.Nodup.getElem_inj_iff hI_nodup).mp h1.choose_spec
    exact congrArg (fun j : Fin dims.length => dims[j]) (Fin.ext hkeq)
  have hd_J : ∀ k : Fin dims.length, d J[k.cast hJ.symm] = dims[k] := by
    intro k
    have hn1 : ¬ ∃ j : Fin dims.length, I[j.cast hI.symm] = J[k.cast hJ.symm] := by
      rintro ⟨j, hj⟩
      exact hIJ_disj _ (hj ▸ List.getElem_mem (j.cast hI.symm).2)
        (List.getElem_mem (k.cast hJ.symm).2)
    have h2 : ∃ j : Fin dims.length, J[j.cast hJ.symm] = J[k.cast hJ.symm] := ⟨k, rfl⟩
    simp only [d, hn1, ↓reduceDIte, h2]
    have hkeq : h2.choose.1 = k.1 := (List.Nodup.getElem_inj_iff hJ_nodup).mp h2.choose_spec
    exact congrArg (fun j : Fin dims.length => dims[j]) (Fin.ext hkeq)
  have hd : HasAxisLen inputs d := by
    intro p hp
    simp only [inputs, List.mem_ofFn] at hp
    obtain ⟨k, rfl⟩ := hp
    simp only [Tensor.unitMatrix_shape, List.map_cons, List.map_nil, hd_I k, hd_J k]
  have hout : ∀ s ∈ I ++ J, ∃ p ∈ inputs, s ∈ p.1 := by
    intro s hs
    rcases List.mem_append.mp hs with hsI | hsJ
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsI
      refine ⟨([I[k], J[k]'(hJ.symm ▸ hI ▸ hk)], Tensor.unitMatrix (dims[k]'(hI ▸ hk))),
        ?_, by simp⟩
      simp only [inputs, List.mem_ofFn]
      exact ⟨⟨k, hI ▸ hk⟩, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsJ
      refine ⟨([I[k]'(hI.symm ▸ hJ ▸ hk), J[k]], Tensor.unitMatrix (dims[k]'(hJ ▸ hk))),
        ?_, by simp⟩
      simp only [inputs, List.mem_ofFn]
      exact ⟨⟨k, hJ ▸ hk⟩, rfl⟩
  have hValid : e.Valid := EinsumExpr.Valid.of_hasAxisLen hd hout
  refine ⟨hValid, ?_⟩
  have hI_map : I.map d = dims := by
    apply List.ext_getElem
    · simp [hI]
    · intro k hk₁ hk₂
      rw [List.getElem_map]
      exact hd_I ⟨k, hk₂⟩
  have hJ_map : J.map d = dims := by
    apply List.ext_getElem
    · simp [hJ]
    · intro k hk₁ hk₂
      rw [List.getElem_map]
      exact hd_J ⟨k, hk₂⟩
  have hshape : (e.evalWith d hd hValid.out_subset_usedSymbols).shape =
      (Tensor.delta (R := R) dims).shape := by
    simp only [EinsumExpr.evalWith_shape, Tensor.delta_shape, e, List.map_append, hI_map, hJ_map]
  rw [e.eval_eq_evalWith hValid hd]
  refine Tensor.ext hshape fun x y hxy => ?_
  have hS : ∀ s, s ∈ e.usedSymbols ↔ s ∈ I ++ J := by
    intro s
    rw [EinsumExpr.mem_usedSymbols]
    constructor
    · rintro ⟨p, hp, hsp⟩
      simp only [e, inputs, List.mem_ofFn] at hp
      obtain ⟨k, rfl⟩ := hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
      rcases hsp with rfl | rfl
      · exact List.mem_append_left _ (List.getElem_mem _)
      · exact List.mem_append_right _ (List.getElem_mem _)
    · intro hs
      exact hout s hs
  have hshape_map : (I ++ J).map d = dims ++ dims := by
    simpa only [EinsumExpr.evalWith_shape, Tensor.delta_shape] using hshape
  let x₀ : Pos ((I ++ J).map d) := x
  let y₀ : Pos (dims ++ dims) := y
  change (e.evalWith d hd hValid.out_subset_usedSymbols).entry x₀ = (Tensor.delta dims).entry y₀
  rw [EinsumExpr.evalWith_entry, Tensor.delta_entry]
  have hidx : ∀ s : e.usedSymbols, ∃ k : Fin (I ++ J).length, (I ++ J)[k] = s.1 := by
    intro s
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((hS s.1).mp s.2)
    exact ⟨⟨k, hk⟩, hget⟩
  let xhat₀ : GlobalPos e.usedSymbols d := fun s =>
    let k := (hidx s).choose
    have hk_eq : (I ++ J)[k] = s.1 := (hidx s).choose_spec
    have hk_map : k.1 < ((I ++ J).map d).length := by simpa only [List.length_map] using k.2
    have hdeq : ((I ++ J).map d)[k.1]'hk_map = d s.1 := by
      rw [List.getElem_map]
      exact congrArg d hk_eq
    Fin.cast hdeq (x₀ ⟨k.1, hk_map⟩)
  have hxhat₀_proj : proj xhat₀ (I ++ J) hValid.out_subset_usedSymbols = x₀ := by
    apply Pos.eq_of_val_eq
    intro k
    have hk_len : k.1 < (I ++ J).length := by simpa only [List.length_map] using k.2
    simp only [proj_val, xhat₀, Fin.val_cast]
    let s : e.usedSymbols := ⟨(I ++ J)[k.1]'hk_len,
      hValid.out_subset_usedSymbols _ (List.getElem_mem hk_len)⟩
    have hkeq : ((hidx s).choose : ℕ) = k.1 :=
      (List.Nodup.getElem_inj_iff hnodup).mp (hidx s).choose_spec
    exact Pos.val_congr x₀ hkeq
  have hfilt : Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols d =>
      proj xhat (I ++ J) hValid.out_subset_usedSymbols = x₀) = {xhat₀} := by
    ext xhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hxhat
      funext s
      have hproj_eq := hxhat.trans hxhat₀_proj.symm
      exact Fin.ext ((proj_eq_proj_iff xhat xhat₀ (I ++ J) _ _).mp hproj_eq s.1 ((hS s.1).mp s.2))
    · rintro rfl; exact hxhat₀_proj
  change (∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols d =>
        proj xhat (I ++ J) hValid.out_subset_usedSymbols = x₀), _) =
      if Pos.fstHalf (s₁ := dims) (s₂ := dims) y₀ = Pos.sndHalf (s₁ := dims) (s₂ := dims) y₀
      then 1 else 0
  rw [hfilt, Finset.sum_singleton]
  have hfactor : ∀ k : Fin e.inputs.length,
      (e.inputs[k]).2.entry
        (Pos.cast (hd _ (List.getElem_mem k.2)).symm
          (proj xhat₀ (e.inputs[k]).1 (fun _ hs => e.mem_usedSymbols_of_getElem k hs))) =
      if (Pos.fstHalf (s₁ := dims) (s₂ := dims) y₀ (k.cast (by simp [e, inputs])) : ℕ) =
          (Pos.sndHalf (s₁ := dims) (s₂ := dims) y₀ (k.cast (by simp [e, inputs])) : ℕ)
      then (1 : R) else 0 := by
    intro k
    have hk_d : k.1 < dims.length := by simpa [e, inputs] using k.2
    have hget : e.inputs[k] =
        ([I[k.1]'(hI.symm ▸ hk_d), J[k.1]'(hJ.symm ▸ hk_d)],
          Tensor.unitMatrix (R := R) dims[k.1]) := by
      simp [e, inputs]
    have hT : (e.inputs[k]).2 = Tensor.unitMatrix (R := R) dims[k.1] := congrArg Prod.snd hget
    have hIpair : (e.inputs[k]).1 =
        [I[k.1]'(hI.symm ▸ hk_d), J[k.1]'(hJ.symm ▸ hk_d)] := congrArg Prod.fst hget
    let pk : Pos (Tensor.unitMatrix (R := R) dims[k.1]).shape :=
      Pos.cast (congrArg Tensor.shape hT)
        (Pos.cast (hd _ (List.getElem_mem k.2)).symm
          (proj xhat₀ (e.inputs[k]).1 (fun _ hs => e.mem_usedSymbols_of_getElem k hs)))
    have hent : (e.inputs[k]).2.entry
        (Pos.cast (hd _ (List.getElem_mem k.2)).symm
          (proj xhat₀ (e.inputs[k]).1 (fun _ hs => e.mem_usedSymbols_of_getElem k hs))) =
        (Tensor.unitMatrix dims[k.1]).entry pk :=
      Tensor.entry_congr hT fun j _ _ => by simp only [pk, Pos.cast_val]
    let pk' : Pos [dims[k.1], dims[k.1]] := pk
    rw [hent]
    change (Tensor.unitMatrix dims[k.1]).entry pk' = _
    rw [Tensor.unitMatrix_entry]
    have hk₁_y : k.1 < (dims ++ dims).length := by simp only [List.length_append]; omega
    have hk₂_y : dims.length + k.1 < (dims ++ dims).length := by
      simp only [List.length_append]; omega
    have hk₁_x : k.1 < ((I ++ J).map d).length := by rw [hshape_map]; exact hk₁_y
    have hk₂_x : dims.length + k.1 < ((I ++ J).map d).length := by rw [hshape_map]; exact hk₂_y
    have hval1 : (pk' ⟨0, by simp⟩ : ℕ) =
        (Pos.fstHalf (s₁ := dims) (s₂ := dims) y₀ ⟨k.1, hk_d⟩ : ℕ) := by
      simp only [Pos.fstHalf_val]
      have h0 := congrArg (fun p : Pos ((I ++ J).map d) => (p ⟨k.1, hk₁_x⟩ : ℕ)) hxhat₀_proj
      simp only [proj_val] at h0
      have hsym : (e.inputs[k]).1[0]'(by rw [hIpair]; simp) =
          (I ++ J)[k.1]'(by simp only [List.length_append]; omega) := by
        rw [List.getElem_append_left (hI.symm ▸ hk_d)]
        simp [e, inputs]
      exact (GlobalPos.val_congr xhat₀ hsym).trans (h0.trans (hxy k.1 hk₁_x hk₁_y))
    have hval2 : (pk' ⟨1, by simp⟩ : ℕ) =
        (Pos.sndHalf (s₁ := dims) (s₂ := dims) y₀ ⟨k.1, hk_d⟩ : ℕ) := by
      simp only [Pos.sndHalf_val]
      have h1 := congrArg (fun p : Pos ((I ++ J).map d) =>
        (p ⟨dims.length + k.1, hk₂_x⟩ : ℕ)) hxhat₀_proj
      simp only [proj_val] at h1
      have hsym : (e.inputs[k]).1[1]'(by rw [hIpair]; simp) =
          (I ++ J)[dims.length + k.1]'(by simp only [List.length_append]; omega) := by
        rw [List.getElem_append_right (by omega)]
        simp only [hIpair, List.getElem_cons_succ, List.getElem_cons_zero]
        have hidx_eq : (⟨dims.length + k.1 - I.length, by omega⟩ : Fin J.length) =
            ⟨k.1, hJ.symm ▸ hk_d⟩ := Fin.ext (by dsimp only; omega)
        exact (congrArg (fun j : Fin J.length => J[j]) hidx_eq).symm
      exact (GlobalPos.val_congr xhat₀ hsym).trans
        (h1.trans (hxy (dims.length + k.1) hk₂_x hk₂_y))
    rw [hval1, hval2]
    rfl
  have hprod_rw :
      (∏ k : Fin e.inputs.length,
        (e.inputs[k]).2.entry
          (Pos.cast (hd _ (List.getElem_mem k.2)).symm
            (proj xhat₀ (e.inputs[k]).1 (fun _ hs => e.mem_usedSymbols_of_getElem k hs)))) =
      ∏ k : Fin dims.length,
        if (Pos.fstHalf (s₁ := dims) (s₂ := dims) y₀ k : ℕ) =
            (Pos.sndHalf (s₁ := dims) (s₂ := dims) y₀ k : ℕ)
        then (1 : R) else 0 := by
    refine Fintype.prod_equiv (finCongr (by simp [e, inputs])) _ _ fun k => ?_
    exact hfactor k
  rw [hprod_rw]
  by_cases hdiag : Pos.fstHalf (s₁ := dims) (s₂ := dims) y₀ =
      Pos.sndHalf (s₁ := dims) (s₂ := dims) y₀
  · simp only [hdiag, ↓reduceIte]
    exact Finset.prod_eq_one fun _ _ => rfl
  · simp only [hdiag, ↓reduceIte]
    have hex : ∃ k : Fin dims.length,
        (Pos.fstHalf (s₁ := dims) (s₂ := dims) y₀ k : ℕ) ≠
          (Pos.sndHalf (s₁ := dims) (s₂ := dims) y₀ k : ℕ) := by
      by_contra hall
      push Not at hall
      exact hdiag (Pos.eq_of_val_eq hall)
    obtain ⟨k₀, hk₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp only [hk₀, ↓reduceIte])

end Papers.arxiv_2509_20020
