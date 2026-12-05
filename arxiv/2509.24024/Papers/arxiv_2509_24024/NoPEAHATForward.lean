module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24024.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 5 (Forward Direction): NoPE-AHAT Recognizes Only Permutation-Invariant Semialgebraic
Languages

This module proves the forward direction of Theorem 5 (`main.tex:678-681`, `th:nope-ahat`) of
Lin & Barcelo (`arXiv:2509.24024`):

- `nope_ahat_imp_permInv_and_semialgebraic`: Over any finite alphabet `α`, every language
  recognized by an unmasked NoPE-AHAT (`InNoPE_AHAT`) is permutation-invariant
  (`IsPermutationInvariant`) and has a semialgebraic Parikh image (`HasSemialgebraicParikh`).

It also provides shared token-multiplicity helpers (`tokOf`, `parikhR`, `tokMult`,
`card_filter_tokOf`, `tokOf_last`) reused by the converse in `NoPEAHAT.lean`.
-/

public section

namespace Papers.arxiv_2509_24024

open PiecewiseLinear

/-! ### Token multiplicity and Parikh vectors -/

/-- Token at position `i` of `w · EOS`, with `none` at `Fin.last w.length`. -/
@[expose]
def tokOf {α : Type*} (w : List α) (i : Fin (w.length + 1)) : Option α :=
  if h : i.val < w.length then some (w[i.val]'h) else none

/-- Real-valued Parikh vector `a ↦ (w.count a : ℝ)`. -/
@[expose]
def parikhR {α : Type*} [DecidableEq α] (w : List α) : α → ℝ :=
  fun a => (parikh w a : ℝ)

/-- Token multiplicity function extending `c : α → ℝ` by `1` on `EOS` (`none`). -/
@[expose]
def tokMult {α : Type*} (c : α → ℝ) : Option α → ℝ
  | none => 1
  | some a => c a

/-- The number of positions in `w` carrying symbol `a` equals `w.count a`. -/
lemma card_filter_getElem_eq {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    (Finset.univ.filter fun j : Fin w.length => w[j.val] = a).card = w.count a := by
  induction w with
  | nil => simp
  | cons b t ih =>
    rw [List.count_cons, Finset.card_filter]
    have hsum : (∑ i : Fin (b :: t).length, if (b :: t)[i.val] = a then 1 else 0) =
        (if b = a then 1 else 0) + ∑ i : Fin t.length, if t[i.val] = a then 1 else 0 := by
      change (∑ i : Fin (t.length + 1), if (b :: t)[i.val] = a then 1 else 0) = _
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsum, ← Finset.card_filter, ih]
    by_cases hba : b = a
    · subst hba; simp [Nat.add_comm]
    · simp [hba, beq_false_of_ne hba]

/-- The real count of positions in `w · EOS` carrying token `t` equals `tokMult (parikhR w) t`. -/
lemma card_filter_tokOf {α : Type*} [DecidableEq α] (w : List α) (t : Option α) :
    ((Finset.univ.filter fun j : Fin (w.length + 1) => tokOf w j = t).card : ℝ) =
      tokMult (parikhR w) t := by
  cases t with
  | none =>
    have hset : (Finset.univ.filter fun j : Fin (w.length + 1) => tokOf w j = none) =
        {Fin.last w.length} := by
      ext j
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_singleton, tokOf]
      split_ifs with hj
      · constructor
        · intro h; exact False.elim h
        · intro h; subst h; exact absurd hj (by simp [Fin.last])
      · constructor
        · intro _; exact Fin.ext (by simp [Fin.last]; omega)
        · intro _; rfl
    rw [hset]
    simp [tokMult]
  | some a =>
    let S : Finset (Fin w.length) := Finset.univ.filter fun j : Fin w.length => w[j.val] = a
    have hset : (Finset.univ.filter fun j : Fin (w.length + 1) => tokOf w j = some a) =
        S.map Fin.castSuccEmb := by
      ext j
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_map, S, Finset.mem_filter,
        Fin.castSuccEmb_apply, tokOf]
      constructor
      · intro h
        split_ifs at h with hj
        exact ⟨⟨j.val, hj⟩, Option.some.inj h, Fin.ext rfl⟩
      · rintro ⟨k, hk, rfl⟩
        simp [k.isLt, hk]
    rw [hset, Finset.card_map, card_filter_getElem_eq]
    rfl

/-- At the final position `Fin.last w.length`, `tokOf w` returns `none` (`EOS`). -/
lemma tokOf_last {α : Type*} (w : List α) : tokOf w (Fin.last w.length) = none := by
  simp [tokOf, Fin.last]

/-! ### Symmetric Parikh-only evaluation of unmasked NoPE-AHAT -/

private noncomputable def symStep {α : Type*} [Fintype α] {r s : ℕ}
    (L : AttentionLayer r s) (c : α → ℝ) (v : Option α → Fin r → ℝ) :
    Option α → Fin s → ℝ := by
  classical
  let P : Finset (Option α) := Finset.univ.filter fun u => 0 < tokMult c u
  exact fun t =>
    let M : Finset (Option α) :=
      P.filter fun u => ∀ u' ∈ P, L.score (v t) (v u') ≤ L.score (v t) (v u)
    let K : ℝ := ∑ u ∈ M, tokMult c u
    let avg : Fin r → ℝ := fun k => (∑ u ∈ M, tokMult c u * v u k) / K
    L.C.eval (appendVec (v t) avg)

private noncomputable def symEvalStack {α : Type*} [Fintype α] {d : ℕ} :
    {s : ℕ} → LayerStack d s → (α → ℝ) → (Option α → Fin d → ℝ) → (Option α → Fin s → ℝ)
  | _, .nil _, _, v => v
  | _, .snoc prev lay _, c, v => symStep lay c (symEvalStack prev c v)

private lemma eval_layer_unmasked_eq_symStep {α : Type*} [Fintype α] [DecidableEq α]
    {r s : ℕ} (L : AttentionLayer r s) (w : List α) (v : Option α → Fin r → ℝ)
    (i : Fin (w.length + 1)) :
    L.eval aha .unmasked (fun j => v (tokOf w j)) i =
      symStep L (parikhR w) v (tokOf w i) := by
  classical
  set t := tokOf w i
  set P : Finset (Option α) := Finset.univ.filter fun u => 0 < tokMult (parikhR w) u
  set M : Finset (Option α) :=
    P.filter fun u => ∀ u' ∈ P, L.score (v t) (v u') ≤ L.score (v t) (v u)
  set Jmax : Finset (Fin (w.length + 1)) :=
    Finset.univ.filter fun j =>
      ∀ j' : Fin (w.length + 1), L.score (v t) (v (tokOf w j')) ≤ L.score (v t) (v (tokOf w j))
  have hP_iff : ∀ u : Option α, u ∈ P ↔ ∃ j : Fin (w.length + 1), tokOf w j = u := by
    intro u
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, ← card_filter_tokOf w u,
      Nat.cast_pos, Finset.card_pos, Finset.Nonempty]
  have hJmax_iff : ∀ j : Fin (w.length + 1), j ∈ Jmax ↔ tokOf w j ∈ M := by
    intro j
    simp only [Jmax, M, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hmax
      refine ⟨(hP_iff _).mpr ⟨j, rfl⟩, fun u' hu' => ?_⟩
      obtain ⟨j', rfl⟩ := (hP_iff u').mp hu'
      exact hmax j'
    · rintro ⟨_, hmax⟩ j'
      exact hmax (tokOf w j') ((hP_iff _).mpr ⟨j', rfl⟩)
  have hJmax_maps : ∀ j ∈ Jmax, tokOf w j ∈ M := fun j hj => (hJmax_iff j).mp hj
  have hfiber_eq : ∀ u ∈ M,
      (Jmax.filter fun j => tokOf w j = u) = Finset.univ.filter fun j => tokOf w j = u := by
    intro u hu
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hJmax_iff]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hu, h⟩⟩
  have hcard : (Jmax.card : ℝ) = ∑ u ∈ M, tokMult (parikhR w) u := by
    calc
      (Jmax.card : ℝ) = ∑ _j ∈ Jmax, (1 : ℝ) := by simp
      _ = ∑ u ∈ M, ∑ _j ∈ Jmax.filter (fun j => tokOf w j = u), (1 : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to hJmax_maps _).symm
      _ = ∑ u ∈ M, tokMult (parikhR w) u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [hfiber_eq u hu]
        simp [card_filter_tokOf]
  have hJmax_dec : ∀ (inst : DecidablePred (fun j : Fin (w.length + 1) =>
        ∀ j' : Fin (w.length + 1),
          L.score (v t) (v (tokOf w j')) ≤ L.score (v t) (v (tokOf w j)))),
      @Finset.filter _ _ inst Finset.univ = Jmax := fun _ => by ext x; simp [Jmax]
  have hP_dec : ∀ (inst : DecidablePred (fun u : Option α => 0 < tokMult (parikhR w) u)),
      @Finset.filter _ _ inst Finset.univ = P := fun _ => by ext u; simp [P]
  have hM_dec : ∀ (inst : DecidablePred (fun u : Option α =>
        ∀ u' ∈ P, L.score (v t) (v u') ≤ L.score (v t) (v u))),
      @Finset.filter _ _ inst P = M := fun _ => by ext u; simp [M]
  simp only [AttentionLayer.eval_unmasked, symStep, hP_dec, hM_dec]
  congr 1
  congr 1
  funext k
  have hsum :
      (∑ j : Fin (w.length + 1),
          aha (fun j' => L.score (v t) (v (tokOf w j'))) j * v (tokOf w j) k) =
        (∑ j ∈ Jmax, v (tokOf w j) k) / (Jmax.card : ℝ) := by
    simp only [aha_eq_ite, hJmax_dec, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun j : Fin (w.length + 1) => j ∈ Jmax) = Jmax := by
      ext j; simp
    rw [hfilt, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, hcard]
  congr 1
  calc
    (∑ j ∈ Jmax, v (tokOf w j) k) =
        ∑ u ∈ M, ∑ j ∈ Jmax.filter (fun j => tokOf w j = u), v (tokOf w j) k :=
      (Finset.sum_fiberwise_of_maps_to hJmax_maps _).symm
    _ = ∑ u ∈ M, tokMult (parikhR w) u * v u k := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hfiber_eq u hu]
      have hcongr :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) => tokOf w j = u),
              v (tokOf w j) k) =
            ∑ _j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) => tokOf w j = u), v u k :=
        Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_filter_tokOf]

private lemma eval_stack_unmasked_eq_symEval {α : Type*} [Fintype α] [DecidableEq α]
    {d s : ℕ} (st : LayerStack d s) (hmode : st.AllMode .unmasked)
    (em : Option α → Fin d → ℝ) (w : List α) :
    st.eval aha (fun j => em (tokOf w j)) =
      fun i => symEvalStack st (parikhR w) em (tokOf w i) := by
  induction st with
  | nil => rfl
  | snoc prev lay mode ih =>
    simp only [LayerStack.allMode_snoc] at hmode
    obtain ⟨hprev, rfl⟩ := hmode
    funext i
    simp only [LayerStack.eval_snoc, ih hprev, symEvalStack]
    exact eval_layer_unmasked_eq_symStep lay w (symEvalStack prev (parikhR w) em) i

private lemma transformer_eval_nope_eq_symEval {α : Type*} [Fintype α] [DecidableEq α]
    {d s : ℕ} (T : Transformer α d s) (hmode : T.layers.AllMode .unmasked)
    (hpe : T.pe = noPE d) (w : List α) :
    T.eval aha w = fun i => symEvalStack T.layers (parikhR w) T.tokenEm (tokOf w i) := by
  have hin : T.inputSeq w = fun j => T.tokenEm (tokOf w j) := by
    funext j c
    simp [Transformer.inputSeq_eq_add, hpe, noPE_eq_zero, tokOf]
  simp only [Transformer.eval_eq_layers, hin]
  exact eval_stack_unmasked_eq_symEval T.layers hmode T.tokenEm w

/-! ### Piecewise rational functions on semialgebraic cell decompositions -/

private structure RatCell (α ι : Type*) where
  dom : Set (α → ℝ)
  dom_sa : TauCeti.IsSemialgebraic dom
  num : ι → MvPolynomial α ℝ
  den : MvPolynomial α ℝ
  den_pos : ∀ c ∈ dom, 0 < MvPolynomial.eval c den

private def nonnegCone (α : Type*) : Set (α → ℝ) := { c | ∀ a, 0 ≤ c a }

private lemma nonnegCone_sa (α : Type*) [Finite α] :
    TauCeti.IsSemialgebraic (nonnegCone α) := by
  have _ : Fintype α := Fintype.ofFinite α
  have heq : nonnegCone α = ⋂ a : α, { c : α →
    ℝ | 0 ≤ MvPolynomial.eval c (MvPolynomial.X a) } := by
    ext c; simp [nonnegCone]
  rw [heq]
  exact TauCeti.IsSemialgebraic.iInter fun a => TauCeti.isSemialgebraic_eval_nonneg _

private def IsPiecewiseRat {α ι : Type*} (F : (α → ℝ) → ι → ℝ) : Prop :=
  ∃ cells : List (RatCell α ι),
    (∀ c ∈ nonnegCone α, ∃ C ∈ cells, c ∈ C.dom) ∧
    ∀ C ∈ cells, ∀ c ∈ C.dom, ∀ i,
      F c i = MvPolynomial.eval c (C.num i) / MvPolynomial.eval c C.den

private lemma isPiecewiseRat_const {α ι : Type*} (v : ι → ℝ) :
    IsPiecewiseRat (fun _ : α → ℝ => v) := by
  refine ⟨[{ dom := Set.univ
             dom_sa := TauCeti.isSemialgebraic_univ
             num := fun i => MvPolynomial.C (v i)
             den := 1
             den_pos := fun _ _ => by simp }], ?_, ?_⟩
  · intro c _; exact ⟨_, List.mem_singleton_self _, trivial⟩
  · intro C hC c _ i
    rw [List.mem_singleton.mp hC]
    simp

private lemma isPiecewiseRat_restrict_nonneg {α ι : Type*} [Finite α]
    {F : (α → ℝ) → ι → ℝ} (hF : IsPiecewiseRat F) :
    ∃ cells : List (RatCell α ι),
      (∀ C ∈ cells, C.dom ⊆ nonnegCone α) ∧
      (∀ c ∈ nonnegCone α, ∃ C ∈ cells, c ∈ C.dom) ∧
      ∀ C ∈ cells, ∀ c ∈ C.dom, ∀ i,
        F c i = MvPolynomial.eval c (C.num i) / MvPolynomial.eval c C.den := by
  obtain ⟨cells, hcov, heval⟩ := hF
  refine ⟨cells.map fun C =>
    { dom := C.dom ∩ nonnegCone α
      dom_sa := C.dom_sa.inter (nonnegCone_sa α)
      num := C.num
      den := C.den
      den_pos := fun c hc => C.den_pos c hc.1 }, ?_, ?_, ?_⟩
  · intro C' hC'
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hC'
    exact Set.inter_subset_right
  · intro c hc
    obtain ⟨C, hC, hcC⟩ := hcov c hc
    exact ⟨_, List.mem_map_of_mem hC, ⟨hcC, hc⟩⟩
  · intro C' hC' c hc' i
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
    exact heval C hC c hc'.1 i

private lemma isPiecewiseRat_pair {α ι₁ ι₂ : Type*}
    {F₁ : (α → ℝ) → ι₁ → ℝ} {F₂ : (α → ℝ) → ι₂ → ℝ}
    (h₁ : IsPiecewiseRat F₁) (h₂ : IsPiecewiseRat F₂) :
    IsPiecewiseRat (fun c => Sum.elim (F₁ c) (F₂ c)) := by
  obtain ⟨cs₁, hcov₁, hev₁⟩ := h₁
  obtain ⟨cs₂, hcov₂, hev₂⟩ := h₂
  let mk (C₁ : RatCell α ι₁) (C₂ : RatCell α ι₂) : RatCell α (ι₁ ⊕ ι₂) :=
    { dom := C₁.dom ∩ C₂.dom
      dom_sa := C₁.dom_sa.inter C₂.dom_sa
      num := Sum.elim (fun i => C₁.num i * C₂.den) (fun j => C₂.num j * C₁.den)
      den := C₁.den * C₂.den
      den_pos := fun c hc => by
        rw [map_mul]
        exact mul_pos (C₁.den_pos c hc.1) (C₂.den_pos c hc.2) }
  refine ⟨cs₁.flatMap fun C₁ => cs₂.map fun C₂ => mk C₁ C₂, ?_, ?_⟩
  · intro c hc
    obtain ⟨C₁, hC₁, hc₁⟩ := hcov₁ c hc
    obtain ⟨C₂, hC₂, hc₂⟩ := hcov₂ c hc
    exact ⟨mk C₁ C₂, List.mem_flatMap.mpr ⟨C₁, hC₁, List.mem_map_of_mem hC₂⟩, ⟨hc₁, hc₂⟩⟩
  · intro C hC c hc idx
    obtain ⟨C₁, hC₁, hC'⟩ := List.mem_flatMap.mp hC
    obtain ⟨C₂, hC₂, rfl⟩ := List.mem_map.mp hC'
    have hd₁ : MvPolynomial.eval c C₁.den ≠ 0 := (C₁.den_pos c hc.1).ne'
    have hd₂ : MvPolynomial.eval c C₂.den ≠ 0 := (C₂.den_pos c hc.2).ne'
    cases idx with
    | inl i =>
      simp only [Sum.elim_inl, mk, map_mul]
      rw [hev₁ C₁ hC₁ c hc.1 i]
      field_simp [hd₁, hd₂]
    | inr j =>
      simp only [Sum.elim_inr, mk, map_mul]
      rw [hev₂ C₂ hC₂ c hc.2 j]
      field_simp [hd₁, hd₂]

private lemma isPiecewiseRat_comp_relu_at {α ι : Type*} [DecidableEq ι]
    {F : (α → ℝ) → ι → ℝ} (hF : IsPiecewiseRat F) (i₀ : ι) :
    IsPiecewiseRat (fun c => Function.update (F c) i₀ (max 0 (F c i₀))) := by
  obtain ⟨cells, hcov, hev⟩ := hF
  let mkPos (C : RatCell α ι) : RatCell α ι :=
    { dom := C.dom ∩ { c | 0 < MvPolynomial.eval c (C.num i₀) }
      dom_sa := C.dom_sa.inter (TauCeti.isSemialgebraic_eval_pos _)
      num := C.num
      den := C.den
      den_pos := fun c hc => C.den_pos c hc.1 }
  let mkNeg (C : RatCell α ι) : RatCell α ι :=
    { dom := C.dom ∩ { c | MvPolynomial.eval c (C.num i₀) ≤ 0 }
      dom_sa := C.dom_sa.inter (TauCeti.isSemialgebraic_eval_nonpos _)
      num := Function.update C.num i₀ 0
      den := C.den
      den_pos := fun c hc => C.den_pos c hc.1 }
  refine ⟨cells.flatMap fun C => [mkPos C, mkNeg C], ?_, ?_⟩
  · intro c hc
    obtain ⟨C, hC, hcC⟩ := hcov c hc
    by_cases hpos : 0 < MvPolynomial.eval c (C.num i₀)
    · exact ⟨mkPos C, List.mem_flatMap.mpr ⟨C, hC, by simp⟩, ⟨hcC, hpos⟩⟩
    · exact ⟨mkNeg C, List.mem_flatMap.mpr ⟨C, hC, by simp⟩, ⟨hcC, le_of_not_gt hpos⟩⟩
  · intro C' hC' c hc' i
    obtain ⟨C, hC, hmem⟩ := List.mem_flatMap.mp hC'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · have hden : 0 < MvPolynomial.eval c C.den := C.den_pos c hc'.1
      by_cases hi : i = i₀
      · subst hi
        have hpos : 0 < MvPolynomial.eval c (C.num i) / MvPolynomial.eval c C.den :=
          div_pos hc'.2 hden
        simp [mkPos, hev C hC c hc'.1 i, le_of_lt hpos]
      · simp [mkPos, hi, hev C hC c hc'.1 i]
    · have hden : 0 < MvPolynomial.eval c C.den := C.den_pos c hc'.1
      by_cases hi : i = i₀
      · subst hi
        have hle : F c i ≤ 0 := by
          rw [hev C hC c hc'.1 i]
          exact div_nonpos_of_nonpos_of_nonneg hc'.2 (le_of_lt hden)
        simp [mkNeg, max_eq_left hle]
      · simp [mkNeg, hi, hev C hC c hc'.1 i]

private lemma isPiecewiseRat_comp_relu_list {α ι : Type*} [DecidableEq ι]
    (l : List ι) {F : (α → ℝ) → ι → ℝ} (hF : IsPiecewiseRat F) :
    IsPiecewiseRat (fun c i => if i ∈ l then max 0 (F c i) else F c i) := by
  induction l with
  | nil => simpa using hF
  | cons a t ih =>
    have hstep := isPiecewiseRat_comp_relu_at ih a
    convert hstep using 1
    funext c i
    by_cases hia : i = a
    · subst hia
      simp only [List.mem_cons, true_or, ↓reduceIte, Function.update_self]
      by_cases hit : i ∈ t
      · simp only [hit, ↓reduceIte]
        exact (max_eq_right (le_max_left 0 _)).symm
      · simp [hit]
    · simp [hia]

private lemma isPiecewiseRat_comp_pl_indexed {α τ : Type*} [Finite τ]
    {r s : ℕ} (f : PiecewiseLinear r s) {F : (α → ℝ) → τ × Fin r → ℝ}
    (hF : IsPiecewiseRat F) :
    IsPiecewiseRat (fun c (p : τ × Fin s) => f.eval (fun k => F c (p.1, k)) p.2) := by
  classical
  have _ : Fintype τ := Fintype.ofFinite τ
  induction f with
  | id => simpa using hF
  | affine f' A b ih =>
    obtain ⟨cells, hcov, hev⟩ := ih
    let mk (C : RatCell α (τ × Fin _)) : RatCell α (τ × Fin _) :=
      { dom := C.dom
        dom_sa := C.dom_sa
        num := fun p => (∑ k, MvPolynomial.C (A p.2 k) * C.num (p.1, k)) +
          MvPolynomial.C (b p.2) * C.den
        den := C.den
        den_pos := C.den_pos }
    refine ⟨cells.map mk, ?_, ?_⟩
    · intro c hc
      obtain ⟨C, hC, hcC⟩ := hcov c hc
      exact ⟨mk C, List.mem_map_of_mem hC, hcC⟩
    · intro C' hC' c hc' p
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
      have hden : MvPolynomial.eval c C.den ≠ 0 := (C.den_pos c hc').ne'
      simp only [eval_affine, mk, map_add, map_sum, map_mul, MvPolynomial.eval_C]
      have hterm : ∀ k, A p.2 k * f'.eval (fun k' => F c (p.1, k')) k =
          (A p.2 k * MvPolynomial.eval c (C.num (p.1, k))) / MvPolynomial.eval c C.den := by
        intro k
        have hk := hev C hC c hc' (p.1, k)
        dsimp only at hk
        rw [hk]
        ring
      simp_rw [hterm]
      rw [← Finset.sum_div]
      field_simp [hden]
  | relu f' i₀ ih =>
    let idxList : List (τ × Fin _) := (Finset.univ : Finset τ).toList.map fun t => (t, i₀)
    have hstep := isPiecewiseRat_comp_relu_list idxList ih
    convert hstep using 1
    funext c ⟨t, j⟩
    simp only [eval_relu, idxList, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
      Prod.mk.injEq, exists_eq_left]
    by_cases hji : j = i₀
    · subst hji; simp
    · simp [hji, Ne.symm hji]

private noncomputable def tokMultPoly {α : Type*} : Option α → MvPolynomial α ℝ
  | none => 1
  | some a => MvPolynomial.X a

private lemma eval_tokMultPoly {α : Type*} (c : α → ℝ) (u : Option α) :
    MvPolynomial.eval c (tokMultPoly u) = tokMult c u := by
  cases u <;> simp [tokMultPoly, tokMult]

private abbrev SymStepIdx (α : Type*) (r : ℕ) :=
  (Option α × Fin r) ⊕ ((Option α × Fin r) ⊕ (Option α × Fin r))

private noncomputable def symStepScorePoly {α : Type*} {r : ℕ}
    (C : RatCell α (SymStepIdx α r)) (t u : Option α) : MvPolynomial α ℝ :=
  ∑ k : Fin r, C.num (Sum.inr (Sum.inl (t, k))) * C.num (Sum.inr (Sum.inr (u, k)))

private noncomputable def symStepKPoly {α : Type*} (M : Option α → Finset (Option α))
    (t : Option α) : MvPolynomial α ℝ :=
  ∑ u ∈ M t, tokMultPoly u

private noncomputable def symStepCell {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (C : RatCell α (SymStepIdx α r))
    (P : Finset (Option α)) (M : Option α → Finset (Option α))
    (hpm : none ∈ P ∧ ∀ t : Option α, (M t).Nonempty ∧ M t ⊆ P) :
    RatCell α (Option α × Fin (r + r)) :=
  let domPos : Set (α → ℝ) := ⋂ u ∈ P, { c | 0 < MvPolynomial.eval c (tokMultPoly u) }
  let domZero : Set (α → ℝ) := ⋂ u ∈ Pᶜ, { c | MvPolynomial.eval c (tokMultPoly u) ≤ 0 }
  let domMax : Set (α → ℝ) :=
    ⋂ t : Option α, ⋂ u ∈ M t, ⋂ u' ∈ P,
      { c | MvPolynomial.eval c (symStepScorePoly C t u') ≤
        MvPolynomial.eval c (symStepScorePoly C t u) }
  let domStrict : Set (α → ℝ) :=
    ⋂ t : Option α, ⋂ u ∈ P \ M t, ⋃ u' ∈ P,
      { c | MvPolynomial.eval c (symStepScorePoly C t u) <
        MvPolynomial.eval c (symStepScorePoly C t u') }
  { dom := C.dom ∩ domPos ∩ domZero ∩ domMax ∩ domStrict
    dom_sa := by
      refine (((C.dom_sa.inter ?_).inter ?_).inter ?_).inter ?_
      · exact TauCeti.IsSemialgebraic.biInter P.finite_toSet fun _ _ =>
          TauCeti.isSemialgebraic_eval_pos _
      · exact TauCeti.IsSemialgebraic.biInter Pᶜ.finite_toSet fun _ _ =>
          TauCeti.isSemialgebraic_eval_nonpos _
      · exact TauCeti.IsSemialgebraic.iInter fun t =>
          TauCeti.IsSemialgebraic.biInter (M t).finite_toSet fun u _ =>
            TauCeti.IsSemialgebraic.biInter P.finite_toSet fun u' _ =>
              TauCeti.isSemialgebraic_eval_le _ _
      · exact TauCeti.IsSemialgebraic.iInter fun t =>
          TauCeti.IsSemialgebraic.biInter (P \ M t).finite_toSet fun u _ =>
            TauCeti.IsSemialgebraic.biUnion P.finite_toSet fun u' _ =>
              TauCeti.isSemialgebraic_eval_lt _ _
    num := fun p =>
      Fin.addCases
        (fun k => C.num (Sum.inl (p.1, k)) * ∏ t' : Option α, symStepKPoly M t')
        (fun k => (∑ u ∈ M p.1, tokMultPoly u * C.num (Sum.inl (u, k))) *
          ∏ t' ∈ Finset.univ.erase p.1, symStepKPoly M t')
        p.2
    den := C.den * ∏ t' : Option α, symStepKPoly M t'
    den_pos := fun c hc => by
      rw [map_mul, map_prod]
      refine mul_pos (C.den_pos c hc.1.1.1.1) (Finset.prod_pos fun t _ => ?_)
      simp only [symStepKPoly, map_sum]
      refine Finset.sum_pos (fun u hu => ?_) (hpm.2 t).1
      have hmem := hc.1.1.1.2
      simp only [domPos, Set.mem_iInter, Set.mem_ofPred_eq] at hmem
      exact hmem u ((hpm.2 t).2 hu) }

private lemma symStep_score_eq {α : Type*} {r s : ℕ} (L : AttentionLayer r s)
    (F : (α → ℝ) → Option α × Fin r → ℝ) (C : RatCell α (SymStepIdx α r)) (c : α → ℝ)
    (hevA : ∀ u k, L.A.eval (fun k' => F c (u, k')) k =
      MvPolynomial.eval c (C.num (Sum.inr (Sum.inl (u, k)))) / MvPolynomial.eval c C.den)
    (hevB : ∀ u k, L.B.eval (fun k' => F c (u, k')) k =
      MvPolynomial.eval c (C.num (Sum.inr (Sum.inr (u, k)))) / MvPolynomial.eval c C.den)
    (t u : Option α) :
    L.score (fun k => F c (t, k)) (fun k => F c (u, k)) =
      MvPolynomial.eval c (symStepScorePoly C t u) / (MvPolynomial.eval c C.den) ^ 2 := by
  simp only [AttentionLayer.score_eq_dot, dot_eq_sum, symStepScorePoly, map_sum, map_mul]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hevA t k, hevB u k]
  ring

private lemma symStepCell_eval {α : Type*} [Fintype α] [DecidableEq α] {r s : ℕ}
    (L : AttentionLayer r s) (F : (α → ℝ) → Option α × Fin r → ℝ)
    (C : RatCell α (SymStepIdx α r)) (P : Finset (Option α)) (M : Option α → Finset (Option α))
    (hpm : none ∈ P ∧ ∀ t : Option α, (M t).Nonempty ∧ M t ⊆ P)
    (c : α → ℝ) (hc : c ∈ (symStepCell C P M hpm).dom)
    (hevV : ∀ u k, F c (u, k) =
      MvPolynomial.eval c (C.num (Sum.inl (u, k))) / MvPolynomial.eval c C.den)
    (hevA : ∀ u k, L.A.eval (fun k' => F c (u, k')) k =
      MvPolynomial.eval c (C.num (Sum.inr (Sum.inl (u, k)))) / MvPolynomial.eval c C.den)
    (hevB : ∀ u k, L.B.eval (fun k' => F c (u, k')) k =
      MvPolynomial.eval c (C.num (Sum.inr (Sum.inr (u, k)))) / MvPolynomial.eval c C.den)
    (p : Option α × Fin (r + r)) :
    (let v : Option α → Fin r → ℝ := fun t k => F c (t, k)
     let Pc : Finset (Option α) := Finset.univ.filter fun u => 0 < tokMult c u
     let Mc : Finset (Option α) :=
       Pc.filter fun u => ∀ u' ∈ Pc, L.score (v p.1) (v u') ≤ L.score (v p.1) (v u)
     let K : ℝ := ∑ u ∈ Mc, tokMult c u
     let avg : Fin r → ℝ := fun k => (∑ u ∈ Mc, tokMult c u * v u k) / K
     appendVec (v p.1) avg p.2) =
      MvPolynomial.eval c ((symStepCell C P M hpm).num p) /
        MvPolynomial.eval c (symStepCell C P M hpm).den := by
  classical
  rcases p with ⟨t, idx⟩
  dsimp only
  have hcC : c ∈ C.dom := hc.1.1.1.1
  have hden_pos : 0 < MvPolynomial.eval c C.den := C.den_pos c hcC
  have hden_ne : MvPolynomial.eval c C.den ≠ 0 := hden_pos.ne'
  have hP_pos : ∀ u ∈ P, 0 < tokMult c u := by
    intro u hu
    have hmem := hc.1.1.1.2
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, eval_tokMultPoly] at hmem
    exact hmem u hu
  have hP_zero : ∀ u ∈ Pᶜ, tokMult c u ≤ 0 := by
    intro u hu
    have hmem := hc.1.1.2
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, eval_tokMultPoly] at hmem
    exact hmem u hu
  have hP_eq : ∀ (inst : DecidablePred (fun u : Option α => 0 < tokMult c u)),
      @Finset.filter _ _ inst Finset.univ = P := fun _ => by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hpos => by by_contra hu; linarith [hP_zero u (Finset.mem_compl.mpr hu)], hP_pos u⟩
  have hM_eq : ∀ (inst : DecidablePred (fun u : Option α =>
        ∀ u' ∈ P, L.score (fun k => F c (t, k)) (fun k => F c (u', k)) ≤
          L.score (fun k => F c (t, k)) (fun k => F c (u, k)))),
      @Finset.filter _ _ inst P = M t := fun _ => by
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨huP, hmax⟩
      by_contra huNotM
      have hmem := hc.2
      simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_sdiff] at hmem
      obtain ⟨u', hu'P, hlt⟩ := hmem t u ⟨huP, huNotM⟩
      have hlt' : L.score (fun k => F c (t, k)) (fun k => F c (u, k)) <
          L.score (fun k => F c (t, k)) (fun k => F c (u', k)) := by
        rw [symStep_score_eq L F C c hevA hevB t u, symStep_score_eq L F C c hevA hevB t u']
        exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos hden_pos)).mpr hlt
      linarith [hmax u' hu'P]
    · intro huM
      refine ⟨(hpm.2 t).2 huM, fun u' hu'P => ?_⟩
      have hmem := hc.1.2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hmem
      rw [symStep_score_eq L F C c hevA hevB t u', symStep_score_eq L F C c hevA hevB t u]
      exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hden_pos)).mpr (hmem t u huM u' hu'P)
  have hK_val : ∀ t', MvPolynomial.eval c (symStepKPoly M t') = ∑ u ∈ M t', tokMult c u := by
    intro t'; simp [symStepKPoly, map_sum, eval_tokMultPoly]
  have hK_pos : ∀ t', 0 < MvPolynomial.eval c (symStepKPoly M t') := by
    intro t'
    rw [hK_val t']
    exact Finset.sum_pos (fun u hu => hP_pos u ((hpm.2 t').2 hu)) (hpm.2 t').1
  have hprodK_ne : (∏ t' : Option α, MvPolynomial.eval c (symStepKPoly M t')) ≠ 0 :=
    (Finset.prod_pos fun t' _ => hK_pos t').ne'
  have herase_ne : (∏ t' ∈ Finset.univ.erase t, MvPolynomial.eval c (symStepKPoly M t')) ≠ 0 :=
    (Finset.prod_pos fun t' _ => hK_pos t').ne'
  have hKt_ne : MvPolynomial.eval c (symStepKPoly M t) ≠ 0 := (hK_pos t).ne'
  have hsplit : (∏ t' : Option α, MvPolynomial.eval c (symStepKPoly M t')) =
      MvPolynomial.eval c (symStepKPoly M t) *
        ∏ t' ∈ Finset.univ.erase t, MvPolynomial.eval c (symStepKPoly M t') :=
    (Finset.mul_prod_erase Finset.univ (fun t' => MvPolynomial.eval c (symStepKPoly M t'))
      (Finset.mem_univ t)).symm
  refine Fin.addCases (fun k => ?_) (fun k => ?_) idx
  · simp only [appendVec_castAdd, symStepCell, Fin.addCases_left, map_mul, map_prod]
    rw [hevV t k]
    field_simp [hden_ne, hprodK_ne]
  · simp only [appendVec_natAdd, hP_eq, hM_eq, symStepCell, Fin.addCases_right, map_mul, map_sum,
      map_prod, eval_tokMultPoly]
    have hsum_v : (∑ u ∈ M t, tokMult c u * F c (u, k)) =
        (∑ u ∈ M t, tokMult c u * MvPolynomial.eval c (C.num (Sum.inl (u, k)))) /
          MvPolynomial.eval c C.den := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hevV u k]; ring
    rw [hsum_v, ← hK_val t, hsplit]
    field_simp [hden_ne, hKt_ne, herase_ne]

private lemma isPiecewiseRat_symStep {α : Type*} [Fintype α]
    {r s : ℕ} (L : AttentionLayer r s) {F : (α → ℝ) → Option α × Fin r → ℝ}
    (hF : IsPiecewiseRat F) :
    IsPiecewiseRat (fun c (p : Option α × Fin s) =>
      symStep L c (fun t k => F c (t, k)) p.1 p.2) := by
  classical
  have hFA : IsPiecewiseRat (fun c (p : Option α × Fin r) =>
      L.A.eval (fun k => F c (p.1, k)) p.2) := isPiecewiseRat_comp_pl_indexed L.A hF
  have hFB : IsPiecewiseRat (fun c (p : Option α × Fin r) =>
      L.B.eval (fun k => F c (p.1, k)) p.2) := isPiecewiseRat_comp_pl_indexed L.B hF
  have hJoint := isPiecewiseRat_pair hF (isPiecewiseRat_pair hFA hFB)
  obtain ⟨cells, _, hcov, hev⟩ := isPiecewiseRat_restrict_nonneg hJoint
  let validPM : List (Finset (Option α) × (Option α → Finset (Option α))) :=
    (Finset.univ.filter fun pm : Finset (Option α) × (Option α → Finset (Option α)) =>
      none ∈ pm.1 ∧ ∀ t : Option α, (pm.2 t).Nonempty ∧ pm.2 t ⊆ pm.1).toList
  have hAppend : IsPiecewiseRat (fun c (p : Option α × Fin (r + r)) =>
      let v : Option α → Fin r → ℝ := fun t k => F c (t, k)
      let P : Finset (Option α) := Finset.univ.filter fun u => 0 < tokMult c u
      let M : Finset (Option α) :=
        P.filter fun u => ∀ u' ∈ P, L.score (v p.1) (v u') ≤ L.score (v p.1) (v u)
      let K : ℝ := ∑ u ∈ M, tokMult c u
      let avg : Fin r → ℝ := fun k => (∑ u ∈ M, tokMult c u * v u k) / K
      appendVec (v p.1) avg p.2) := by
    let allCells : List (RatCell α (Option α × Fin (r + r))) :=
      cells.flatMap fun C =>
        validPM.attach.map fun ⟨pm, hpm⟩ =>
          symStepCell C pm.1 pm.2 (Finset.mem_filter.mp (Finset.mem_toList.mp hpm)).2
    refine ⟨allCells, ?_, ?_⟩
    · intro c hc
      obtain ⟨C, hC, hcC⟩ := hcov c hc
      have hevA : ∀ u k, L.A.eval (fun k' => F c (u, k')) k =
          MvPolynomial.eval c (C.num (Sum.inr (Sum.inl (u, k)))) / MvPolynomial.eval c C.den :=
        fun u k => by simpa using hev C hC c hcC (Sum.inr (Sum.inl (u, k)))
      have hevB : ∀ u k, L.B.eval (fun k' => F c (u, k')) k =
          MvPolynomial.eval c (C.num (Sum.inr (Sum.inr (u, k)))) / MvPolynomial.eval c C.den :=
        fun u k => by simpa using hev C hC c hcC (Sum.inr (Sum.inr (u, k)))
      have hden_pos : 0 < MvPolynomial.eval c C.den := C.den_pos c hcC
      let v : Option α → Fin r → ℝ := fun t k => F c (t, k)
      let Pc : Finset (Option α) := Finset.univ.filter fun u => 0 < tokMult c u
      let Mc : Option α → Finset (Option α) := fun t =>
        Pc.filter fun u => ∀ u' ∈ Pc, L.score (v t) (v u') ≤ L.score (v t) (v u)
      have hnone : none ∈ Pc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [tokMult]⟩
      have hMc_ne : ∀ t, (Mc t).Nonempty := fun t => by
        obtain ⟨u0, hu0, hmax⟩ :=
          Finset.exists_max_image Pc (fun u => L.score (v t) (v u)) ⟨none, hnone⟩
        exact ⟨u0, Finset.mem_filter.mpr ⟨hu0, hmax⟩⟩
      have hpm_ok : none ∈ Pc ∧ ∀ t, (Mc t).Nonempty ∧ Mc t ⊆ Pc :=
        ⟨hnone, fun t => ⟨hMc_ne t, Finset.filter_subset _ _⟩⟩
      have hpm_mem : (Pc, Mc) ∈ validPM :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm_ok⟩)
      refine ⟨symStepCell C Pc Mc hpm_ok, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨C, hC, List.mem_map.mpr
          ⟨⟨(Pc, Mc), hpm_mem⟩, List.mem_attach _ _, rfl⟩⟩
      · refine ⟨⟨⟨⟨hcC, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · simp only [Set.mem_iInter, Set.mem_ofPred_eq, eval_tokMultPoly]
          intro u hu; exact (Finset.mem_filter.mp hu).2
        · simp only [Set.mem_iInter, Set.mem_ofPred_eq, eval_tokMultPoly, Finset.mem_compl]
          intro u hu
          simp only [Pc, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
          exact hu
        · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
          intro t u hu u' hu'
          have hle := (Finset.mem_filter.mp hu).2 u' hu'
          rw [symStep_score_eq L F C c hevA hevB t u',
            symStep_score_eq L F C c hevA hevB t u] at hle
          exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hden_pos)).mp hle
        · simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_sdiff]
          intro t u ⟨huP, huNotM⟩
          simp only [Mc, Finset.mem_filter, huP, true_and, not_forall, not_le] at huNotM
          obtain ⟨u', hu'P, hlt⟩ := huNotM
          rw [symStep_score_eq L F C c hevA hevB t u,
            symStep_score_eq L F C c hevA hevB t u'] at hlt
          exact ⟨u', hu'P, (div_lt_div_iff_of_pos_right (sq_pos_of_pos hden_pos)).mp hlt⟩
    · intro C' hC' c hc' p
      obtain ⟨C, hC, hmem⟩ := List.mem_flatMap.mp hC'
      obtain ⟨⟨pm, hpm⟩, _, rfl⟩ := List.mem_map.mp hmem
      have hcC : c ∈ C.dom := hc'.1.1.1.1
      have hevV : ∀ u k, F c (u, k) =
          MvPolynomial.eval c (C.num (Sum.inl (u, k))) / MvPolynomial.eval c C.den :=
        fun u k => by simpa using hev C hC c hcC (Sum.inl (u, k))
      have hevA : ∀ u k, L.A.eval (fun k' => F c (u, k')) k =
          MvPolynomial.eval c (C.num (Sum.inr (Sum.inl (u, k)))) / MvPolynomial.eval c C.den :=
        fun u k => by simpa using hev C hC c hcC (Sum.inr (Sum.inl (u, k)))
      have hevB : ∀ u k, L.B.eval (fun k' => F c (u, k')) k =
          MvPolynomial.eval c (C.num (Sum.inr (Sum.inr (u, k)))) / MvPolynomial.eval c C.den :=
        fun u k => by simpa using hev C hC c hcC (Sum.inr (Sum.inr (u, k)))
      exact symStepCell_eval L F C pm.1 pm.2 _ c hc' hevV hevA hevB p
  have hStep := isPiecewiseRat_comp_pl_indexed L.C hAppend
  convert hStep using 1
  funext c ⟨t, j⟩
  simp only [symStep]

private lemma isPiecewiseRat_symEvalStack {α : Type*} [Fintype α]
    {d s : ℕ} (st : LayerStack d s) (em : Option α → Fin d → ℝ) :
    IsPiecewiseRat (fun c (p : Option α × Fin s) => symEvalStack st c em p.1 p.2) := by
  induction st with
  | nil => exact isPiecewiseRat_const (fun p : Option α × Fin d => em p.1 p.2)
  | snoc prev lay _ ih => simpa only [symEvalStack] using isPiecewiseRat_symStep lay ih

/-- **Forward direction of Theorem 5 (`main.tex:678-681`)**: Every language recognized by an
unmasked NoPE-AHAT over a finite alphabet `α` is permutation-invariant and has a semialgebraic
Parikh image. -/
theorem nope_ahat_imp_permInv_and_semialgebraic {α : Type*} [Finite α] [DecidableEq α]
    {L : Language α} (hL : InNoPE_AHAT L) :
    IsPermutationInvariant L ∧ HasSemialgebraicParikh L := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  obtain ⟨d, s, T, hmode, hpe, rfl⟩ := hL
  have hacc : ∀ w : List α, w ∈ T.accepts aha ↔
      0 < dot T.acceptVec (symEvalStack T.layers (parikhR w) T.tokenEm none) := by
    intro w
    change 0 < dot T.acceptVec (T.eval aha w (Fin.last w.length)) ↔ _
    rw [transformer_eval_nope_eq_symEval T hmode hpe w]
    dsimp only
    rw [tokOf_last]
  refine ⟨?_, ?_⟩
  · intro w₁ w₂ hperm
    have hpar : parikhR w₁ = parikhR w₂ := by
      funext a; simp [parikhR, parikh_eq_count, hperm.count_eq a]
    rw [hacc w₁, hacc w₂, hpar]
  · have hPR := isPiecewiseRat_symEvalStack T.layers T.tokenEm
    obtain ⟨cells, _, hcov, hev⟩ := isPiecewiseRat_restrict_nonneg hPR
    let S : Set (α → ℝ) :=
      ⋃ C ∈ cells,
        (C.dom ∩ { c | 0 < MvPolynomial.eval c
          (∑ k : Fin s, MvPolynomial.C (T.acceptVec k) * C.num (none, k)) })
    have hS_sa : TauCeti.IsSemialgebraic S := by
      refine TauCeti.IsSemialgebraic.biUnion (List.finite_toSet cells) fun C _ => ?_
      exact C.dom_sa.inter (TauCeti.isSemialgebraic_eval_pos _)
    refine ⟨S, hS_sa, fun v => ?_⟩
    obtain ⟨w, hw⟩ := exists_word_parikh v
    have hparR : parikhR w = fun a => (v a : ℝ) := by
      funext a; simp [parikhR, hw]
    have hmem_nonneg : (fun a => (v a : ℝ)) ∈ nonnegCone α := fun a => Nat.cast_nonneg _
    have hS_iff : (fun a => (v a : ℝ)) ∈ S ↔
        0 < dot T.acceptVec (symEvalStack T.layers (fun a => (v a : ℝ)) T.tokenEm none) := by
      constructor
      · intro hmem
        simp only [S, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq] at hmem
        obtain ⟨C, hC, hcC, hpos⟩ := hmem
        have hden : 0 < MvPolynomial.eval (fun a => (v a : ℝ)) C.den := C.den_pos _ hcC
        have hdot : dot T.acceptVec (symEvalStack T.layers (fun a => (v a : ℝ)) T.tokenEm none) =
            MvPolynomial.eval (fun a => (v a : ℝ))
              (∑ k : Fin s, MvPolynomial.C (T.acceptVec k) * C.num (none, k)) /
              MvPolynomial.eval (fun a => (v a : ℝ)) C.den := by
          simp only [dot_eq_sum, map_sum, map_mul, MvPolynomial.eval_C]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hev C hC _ hcC (none, k)]
          ring
        rw [hdot]
        exact div_pos hpos hden
      · intro hpos
        obtain ⟨C, hC, hcC⟩ := hcov _ hmem_nonneg
        have hden : 0 < MvPolynomial.eval (fun a => (v a : ℝ)) C.den := C.den_pos _ hcC
        have hdot : dot T.acceptVec (symEvalStack T.layers (fun a => (v a : ℝ)) T.tokenEm none) =
            MvPolynomial.eval (fun a => (v a : ℝ))
              (∑ k : Fin s, MvPolynomial.C (T.acceptVec k) * C.num (none, k)) /
              MvPolynomial.eval (fun a => (v a : ℝ)) C.den := by
          simp only [dot_eq_sum, map_sum, map_mul, MvPolynomial.eval_C]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hev C hC _ hcC (none, k)]
          ring
        rw [hdot] at hpos
        have hnum_pos : 0 < MvPolynomial.eval (fun a => (v a : ℝ))
            (∑ k : Fin s, MvPolynomial.C (T.acceptVec k) * C.num (none, k)) :=
          (div_pos_iff_of_pos_right hden).mp hpos
        simp only [S, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨C, hC, hcC, hnum_pos⟩
    rw [hS_iff, ← hparR]
    constructor
    · rintro ⟨w', hw'acc, hw'par⟩
      have hperm : w'.Perm w := parikh_perm_iff.mp (hw'par.trans hw.symm)
      have hpar_eq : parikhR w' = parikhR w := by
        funext a; simp [parikhR, parikh_eq_count, hperm.count_eq a]
      rw [← hpar_eq]
      exact (hacc w').mp hw'acc
    · intro hpos
      exact ⟨w, (hacc w).mpr hpos, hw⟩

theorem tokOf_eq_ite {α : Type*} (w : List α) (i : Fin (w.length + 1)) :
    tokOf w i = if h : i.val < w.length then some (w[i.val]'h) else none := rfl

theorem parikhR_eq_cast {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    parikhR w a = (parikh w a : ℝ) := rfl

theorem tokMult_none {α : Type*} (v : α → ℝ) : tokMult v none = 1 := rfl

theorem tokMult_some {α : Type*} (v : α → ℝ) (a : α) : tokMult v (some a) = v a := rfl

end Papers.arxiv_2509_24024
