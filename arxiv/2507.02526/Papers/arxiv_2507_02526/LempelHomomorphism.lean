module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New
   orientable sequences", arXiv:2507.02526, https://arxiv.org/abs/2507.02526, DOI:
   https://doi.org/10.1007/s00236-026-00528-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02526.OrientableCorrespondence
import Mathlib.Tactic.Ring

/-!
# Generalized Lempel Homomorphism and Finite Word Enumeration

The generalized Lempel difference homomorphism $D_\beta : B_k(n) \to B_k(n - 1)$ and
kernel-reducible enumeration helpers over `Fin d → ZMod k` (`arXiv:2507.02526v1`, Chris J. Mitchell
and Peter R. Wild, *New orientable sequences*, Lean with standard axioms):

1. **Kernel-reducible word enumeration over `ZMod k`**:
   `allZModWords`, `forall_zmodWord_iff_all`, and `card_filter_zmodWord_eq_countP` supporting
   decidable exhaustive verification and counting over `Fin d → ZMod k`.
2. **Generalized Lempel homomorphism (`lempelMap`, `lempelDiff`, `lempelDigraphHom`)**:
   the difference operator $D_\beta$ mapping $(a_0, \dots, a_{n - 1})$ to
   $(\beta(a_1 - a_0), \dots, \beta(a_{n - 1} - a_{n - 2}))$, its digraph homomorphism
   `lempelDigraphHom` from $B_k(n)$ to $B_k(n - 1)$, interaction with reversal and boundary
   constructors, prefix-sum reconstruction `lempelReconstruct`, fiber equivalence
   `lempelFiberEquiv`, and coprimality characterizations of surjectivity and uniform preimage
   cardinality $k$ (`surjective_lempelMap_iff_coprime`,
   `card_preimage_lempelMap_eq_iff_coprime`).

## Main declarations

- `allZModWords`, `mem_allZModWords`, `nodup_allZModWords`, `forall_zmodWord_iff_all`,
  `card_filter_zmodWord_eq_countP`
- `lempelMap`, `lempelDiff`, `lempelDigraphHom`, `lempelReconstruct`, `lempelFiberEquiv`
- `surjective_lempelMap_iff_coprime`, `card_preimage_lempelMap_eq_iff_coprime`

## Source correspondence

Formalizes Section 5.1 (`\label{Lempel}`, Definition 5.1, Lemma 5.2, lines 1124–1145) of
`arXiv:2507.02526` (`Orientable_tuple_construction_250703_w_bbl.tex`,
`arXiv:2507.02526v1`).

## Formalization notes

Formalization note on Section 5.1 (`\label{Lempel}`, lines 1130–1141 of `arXiv:2507.02526v1`):
- Definition 5.1 introduces $D_\beta$ with $\beta \in \mathbb{Z}_k^*$, whereas line 1136 and
  Lemma 5.2 characterize surjectivity and uniform preimage size $k$ of $D_\beta$ by
  $\gcd(\beta, k) = 1$; `lempelMap` is accordingly defined for arbitrary $\beta \in \mathbb{Z}_k$,
  and the coprimality characterizations are stated under $n \ge 2$ (for $n = 1$, $\mathbb{Z}_k^0$ is
  a singleton so every $\beta$ yields a surjective map with preimage size $k$).
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2507_02526

/-! ### 1. Kernel-Reducible Word Enumeration over `ZMod k` -/

section WordEnumerationHelper

/-- Canonical duplicate-free list of all words in `Fin d → ZMod k`. -/
def allZModWords (k : ℕ) : (d : ℕ) → List (Fin d → ZMod k)
  | 0 => [fun i ↦ i.elim0]
  | d + 1 =>
    (List.finRange k).flatMap fun s : Fin k ↦
      (allZModWords k d).map fun y ↦ Fin.cons (s.1 : ZMod k) y

/-- When `[NeZero k]`, every word `u : Fin d → ZMod k` belongs to `allZModWords k d`. -/
theorem mem_allZModWords {k : ℕ} [NeZero k] :
    ∀ {d : ℕ} (u : Fin d → ZMod k), u ∈ allZModWords k d
  | 0, u => by
    simp only [allZModWords, List.mem_singleton]
    ext i; exact i.elim0
  | d + 1, u => by
    simp only [allZModWords, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    refine ⟨⟨(u 0).val, (u 0).val_lt⟩, Fin.tail u, mem_allZModWords (Fin.tail u), ?_⟩
    rw [ZMod.natCast_zmod_val, Fin.cons_self_tail]

/-- When `[NeZero k]`, `allZModWords k d` is duplicate-free. -/
theorem nodup_allZModWords {k : ℕ} [NeZero k] :
    ∀ (d : ℕ), (allZModWords k d).Nodup
  | 0 => List.nodup_singleton _
  | d + 1 => by
    rw [allZModWords, List.nodup_flatMap]
    refine ⟨fun s _ ↦ (nodup_allZModWords d).map fun y₁ y₂ h ↦ by
      simpa only [Fin.tail_cons] using congrArg Fin.tail h, ?_⟩
    refine (List.nodup_finRange k).pairwise_of_forall_ne fun s₁ _ s₂ _ hne ↦ ?_
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro u hu₁ hu₂
    obtain ⟨y₁, _, rfl⟩ := List.mem_map.mp hu₁
    obtain ⟨y₂, _, hEq⟩ := List.mem_map.mp hu₂
    have h0 : (s₁.1 : ZMod k) = (s₂.1 : ZMod k) := by
      simpa using (congrFun hEq 0).symm
    have hval : s₁.1 = s₂.1 := by
      simpa [ZMod.val_natCast_of_lt s₁.2, ZMod.val_natCast_of_lt s₂.2] using
        congrArg ZMod.val h0
    exact hne (Fin.ext hval)

/-- Universal quantification over `Fin d → ZMod k` reduces to `List.all` on `allZModWords k d`. -/
theorem forall_zmodWord_iff_all {k d : ℕ} [NeZero k]
    (P : (Fin d → ZMod k) → Prop) [DecidablePred P] :
    (∀ u : Fin d → ZMod k, P u) ↔ (allZModWords k d).all (fun u ↦ decide (P u)) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h u _ ↦ h u, fun h u ↦ h u (mem_allZModWords u)⟩

/-- Filtered Finset cardinality over `Fin d → ZMod k` reduces to `List.countP` on
`allZModWords k d`. -/
theorem card_filter_zmodWord_eq_countP {k d : ℕ} [NeZero k]
    (P : (Fin d → ZMod k) → Prop) [DecidablePred P] :
    #{u : Fin d → ZMod k | P u} = (allZModWords k d).countP (fun u ↦ decide (P u)) := by
  classical
  have huniv : (allZModWords k d).toFinset = (univ : Finset (Fin d → ZMod k)) := by
    ext u; simp [mem_allZModWords u]
  have hdec : (univ.filter P) =
      (allZModWords k d).toFinset.filter (fun u ↦ decide (P u) = true) := by
    rw [huniv]; ext u; simp
  rw [hdec, ← List.toFinset_filter, List.card_toFinset,
    List.dedup_eq_self.mpr ((nodup_allZModWords d).filter _), ← List.countP_eq_length_filter]

end WordEnumerationHelper

/-! ### 2. The Generalized Lempel Homomorphism (`Section 5.1`) -/

section LempelHomomorphism

/-- The generalized Lempel map `D_β : (Fin n → ZMod k) → (Fin (n - 1) → ZMod k)` sending
`(a_0, ..., a_{n-1})` to `(β(a_1 - a_0), ..., β(a_{n-1} - a_{n-2}))`. -/
def lempelMap {k n : ℕ} (β : ZMod k) (a : Fin n → ZMod k) : Fin (n - 1) → ZMod k :=
  fun i ↦ β * (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩)

lemma lempelMap_def {k n : ℕ} (β : ZMod k) (a : Fin n → ZMod k) :
    lempelMap β a = fun i ↦ β * (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) := rfl

@[simp, grind =] theorem lempelMap_apply {k n : ℕ} (β : ZMod k) (a : Fin n → ZMod k)
    (i : Fin (n - 1)) :
    lempelMap β a i = β * (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) := rfl

/-- The standard Lempel difference operator `D = D_1`, sending `(a_0, ..., a_{n-1})` to
`(a_1 - a_0, ..., a_{n-1} - a_{n-2})`. -/
abbrev lempelDiff {k n : ℕ} (a : Fin n → ZMod k) : Fin (n - 1) → ZMod k :=
  lempelMap 1 a

/-- Coordinate evaluation of `lempelDiff`. -/
theorem lempelDiff_apply {k n : ℕ} (a : Fin n → ZMod k) (i : Fin (n - 1)) :
    lempelDiff a i = a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩ := by
  simp

/-- Pointwise expression of `lempelMap β a` as `β • (wordSuffix a - wordPrefix a)`. -/
theorem lempelMap_eq_smul_sub {k n : ℕ} (β : ZMod k) (a : Fin n → ZMod k) :
    lempelMap β a = β • (wordSuffix a - wordPrefix a) := rfl

/-- Pointwise expression of `lempelDiff a` as `wordSuffix a - wordPrefix a`. -/
theorem lempelDiff_eq_sub {k n : ℕ} (a : Fin n → ZMod k) :
    lempelDiff a = wordSuffix a - wordPrefix a := by
  ext i; simp

/-- `lempelMap β` scales `lempelDiff` by `β`. -/
theorem lempelMap_eq_smul_lempelDiff {k n : ℕ} (β : ZMod k) (a : Fin n → ZMod k) :
    lempelMap β a = β • lempelDiff a := by
  ext i; simp

/-- The generalized Lempel digraph homomorphism from `zmodDeBruijnDigraph k n` to
`zmodDeBruijnDigraph k (n - 1)`. -/
def lempelDigraphHom (k n : ℕ) (β : ZMod k) :
    (zmodDeBruijnDigraph k n).Hom (zmodDeBruijnDigraph k (n - 1)) where
  toFun := lempelMap β
  map_rel' {x y} h := by
    rw [zmodDeBruijnDigraph_adj] at h ⊢
    intro i hi
    simp only [lempelMap_apply]
    rw [h i (by omega), h (i + 1) (by omega)]

@[simp] theorem lempelDigraphHom_apply (k n : ℕ) (β : ZMod k) (a : Fin n → ZMod k) :
    lempelDigraphHom k n β a = lempelMap β a := rfl

@[simp, grind =] theorem wordPrefix_lempelMap {k n : ℕ} (β : ZMod k) (a : Fin n → ZMod k) :
    wordPrefix (lempelMap β a) = lempelMap β (wordPrefix a) := by
  ext i; rfl

@[simp, grind =] theorem wordSuffix_lempelMap {k n : ℕ} (β : ZMod k) (a : Fin n → ZMod k) :
    wordSuffix (lempelMap β a) = lempelMap β (wordSuffix a) := by
  ext i; rfl

/-- Reversing a word negates and reverses its image under `lempelMap β`. -/
@[simp, grind =] theorem lempelMap_reverseWord {k n : ℕ} (β : ZMod k) (a : Fin n → ZMod k) :
    lempelMap β (reverseWord a) = -reverseWord (lempelMap β a) := by
  ext ⟨i, hi⟩
  simp only [lempelMap_apply, Pi.neg_apply, reverseWord_apply_mk]
  have h1 : a ⟨n - 1 - (i + 1), by omega⟩ = a ⟨n - 1 - 1 - i, by omega⟩ := by
    congr 1; ext; dsimp; omega
  have h2 : a ⟨n - 1 - 1 - i + 1, by omega⟩ = a ⟨n - 1 - i, by omega⟩ := by
    congr 1; ext; dsimp; omega
  rw [h1, h2]; ring

/-- Reversing a word negates and reverses its Lempel difference `lempelDiff a`. -/
theorem lempelDiff_reverseWord {k n : ℕ} (a : Fin n → ZMod k) :
    lempelDiff (reverseWord a) = -reverseWord (lempelDiff a) :=
  lempelMap_reverseWord 1 a

/-- Interaction of `lempelMap β` with `consWord` for `2 ≤ n`. -/
theorem lempelMap_consWord {k n : ℕ} (hn : 2 ≤ n) (β : ZMod k) (s : ZMod k)
    (y : Fin (n - 1) → ZMod k) :
    lempelMap β (consWord s y) = consWord (β * (y ⟨0, by omega⟩ - s)) (lempelMap β y) := by
  ext ⟨j, hj⟩
  rcases j with _ | j'
  · simp [consWord_apply]
  · simp only [lempelMap_apply, consWord_apply, Nat.add_one_ne_zero, ↓reduceDIte]
    congr 2

/-- Interaction of `lempelDiff` with `consWord` for `2 ≤ n`. -/
theorem lempelDiff_consWord {k n : ℕ} (hn : 2 ≤ n) (s : ZMod k) (y : Fin (n - 1) → ZMod k) :
    lempelDiff (consWord s y) = consWord (y ⟨0, by omega⟩ - s) (lempelDiff y) := by
  simpa using lempelMap_consWord hn 1 s y

/-- Interaction of `lempelMap β` with `snocWord` for `2 ≤ n`. -/
theorem lempelMap_snocWord {k n : ℕ} (hn : 2 ≤ n) (β : ZMod k) (x : Fin (n - 1) → ZMod k)
    (t : ZMod k) :
    lempelMap β (snocWord x t) =
      snocWord (lempelMap β x) (β * (t - x ⟨n - 2, by omega⟩)) := by
  ext ⟨j, hj⟩
  simp only [lempelMap_apply, snocWord_apply]
  by_cases hlt : j < n - 1 - 1
  · have h1 : j + 1 < n - 1 := by omega
    have h2 : j < n - 1 := by omega
    simp only [hlt, h1, h2, ↓reduceDIte]
  · obtain rfl : j = n - 2 := by omega
    have h1 : ¬ (n - 2 + 1 < n - 1) := by omega
    have h2 : n - 2 < n - 1 := by omega
    simp only [hlt, h1, h2, ↓reduceDIte]

/-- Interaction of `lempelDiff` with `snocWord` for `2 ≤ n`. -/
theorem lempelDiff_snocWord {k n : ℕ} (hn : 2 ≤ n) (x : Fin (n - 1) → ZMod k) (t : ZMod k) :
    lempelDiff (snocWord x t) = snocWord (lempelDiff x) (t - x ⟨n - 2, by omega⟩) := by
  simpa using lempelMap_snocWord hn 1 x t

/-- Prefix-sum word in `Fin n → ZMod k` with initial symbol `c` and scaled increments `γ * y_j`. -/
def lempelReconstruct {k n : ℕ} (γ c : ZMod k) (y : Fin (n - 1) → ZMod k) : Fin n → ZMod k :=
  fun i ↦ c + ∑ j : Fin i.1, γ * y ⟨j.1, by omega⟩

lemma lempelReconstruct_def {k n : ℕ} (γ c : ZMod k) (y : Fin (n - 1) → ZMod k) :
    lempelReconstruct γ c y = fun i ↦ c + ∑ j : Fin i.1, γ * y ⟨j.1, by omega⟩ := rfl

@[simp] theorem lempelReconstruct_mk_zero {k n : ℕ} (hn : 1 ≤ n) (γ c : ZMod k)
    (y : Fin (n - 1) → ZMod k) :
    lempelReconstruct γ c y ⟨0, hn⟩ = c := by
  simp [lempelReconstruct_def]

/-- Applying `lempelMap β` to `lempelReconstruct γ c y` yields `(β * γ) • y`. -/
theorem lempelMap_lempelReconstruct {k n : ℕ} (β γ c : ZMod k) (y : Fin (n - 1) → ZMod k) :
    lempelMap β (lempelReconstruct γ c y) = (β * γ) • y := by
  ext ⟨i, hi⟩
  simp only [lempelMap_apply, lempelReconstruct_def, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  ring

/-- Reconstructing from `lempelMap β a` with `γ * β = 1` recovers `a` (`1 ≤ n`). -/
theorem lempelReconstruct_lempelMap {k n : ℕ} (hn : 1 ≤ n) {β γ : ZMod k} (hγβ : γ * β = 1)
    (a : Fin n → ZMod k) :
    lempelReconstruct γ (a ⟨0, hn⟩) (lempelMap β a) = a := by
  suffices hstep : ∀ (m : ℕ) (hm : m < n),
      a ⟨0, hn⟩ + ∑ j : Fin m, γ * lempelMap β a ⟨j.1, by omega⟩ = a ⟨m, hm⟩ by
    ext ⟨m, hm⟩; exact hstep m hm
  intro m; induction m with
  | zero => intro hm; simp
  | succ m ih =>
    intro hm
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (Nat.lt_of_succ_lt hm)
    have hsum : (∑ i : Fin m, γ * lempelMap β a ⟨(Fin.castSucc i).1, by omega⟩) =
        ∑ j : Fin m, γ * lempelMap β a ⟨j.1, by omega⟩ :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.val_castSucc]
    have hlast : γ * lempelMap β a ⟨(Fin.last m).1, by omega⟩ =
        a ⟨m + 1, hm⟩ - a ⟨m, Nat.lt_of_succ_lt hm⟩ := by
      simp only [Fin.val_last, lempelMap_apply]
      calc γ * (β * (a ⟨m + 1, hm⟩ - a ⟨m, Nat.lt_of_succ_lt hm⟩))
          = (γ * β) * (a ⟨m + 1, hm⟩ - a ⟨m, Nat.lt_of_succ_lt hm⟩) := by ring
        _ = a ⟨m + 1, hm⟩ - a ⟨m, Nat.lt_of_succ_lt hm⟩ := by rw [hγβ, one_mul]
    rw [hsum, hlast, ← add_assoc, hprev, add_sub_cancel]

/-- Fiber characterization of `lempelMap β` when `IsUnit β` and `1 ≤ n`: `lempelMap β a = y` if and
only if `a` equals the prefix-sum reconstruction from `a 0` and `(β⁻¹) • y`. -/
theorem lempelMap_eq_iff {k n : ℕ} (hn : 1 ≤ n) {β : ZMod k} (hβ : IsUnit β)
    {a : Fin n → ZMod k} {y : Fin (n - 1) → ZMod k} :
    lempelMap β a = y ↔ a = lempelReconstruct (↑hβ.unit⁻¹) (a ⟨0, hn⟩) y := by
  have hβγ : β * (↑hβ.unit⁻¹ : ZMod k) = 1 := by simp
  have hγβ : (↑hβ.unit⁻¹ : ZMod k) * β = 1 := by simp
  refine ⟨fun h ↦ by rw [← h, lempelReconstruct_lempelMap hn hγβ], fun h ↦ ?_⟩
  rw [h, lempelMap_lempelReconstruct, hβγ, one_smul]

/-- Canonical bijection between initial symbols `ZMod k` and the fiber `{x | lempelMap β x = y}`
for `1 ≤ n` and `IsUnit β`. -/
noncomputable def lempelFiberEquiv {k n : ℕ} (hn : 1 ≤ n) {β : ZMod k} (hβ : IsUnit β)
    (y : Fin (n - 1) → ZMod k) :
    ZMod k ≃ {x : Fin n → ZMod k // lempelMap β x = y} where
  toFun c :=
    ⟨lempelReconstruct (↑hβ.unit⁻¹) c y, by
      have hβγ : β * (↑hβ.unit⁻¹ : ZMod k) = 1 := by simp
      rw [lempelMap_lempelReconstruct, hβγ, one_smul]⟩
  invFun x := x.1 ⟨0, hn⟩
  left_inv c := lempelReconstruct_mk_zero hn _ c y
  right_inv x := Subtype.ext ((lempelMap_eq_iff hn hβ).mp x.2).symm

@[simp] theorem lempelFiberEquiv_symm_apply {k n : ℕ} (hn : 1 ≤ n) {β : ZMod k} (hβ : IsUnit β)
    (y : Fin (n - 1) → ZMod k) (x : {x : Fin n → ZMod k // lempelMap β x = y}) :
    (lempelFiberEquiv hn hβ y).symm x = x.1 ⟨0, hn⟩ := rfl

private lemma isUnit_zmod_iff_coprime {k : ℕ} [NeZero k] (β : ZMod k) :
    IsUnit β ↔ Nat.Coprime β.val k := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := h
    exact ZMod.val_coe_unit_coprime u
  · have hu : IsUnit (β.val : ZMod k) := by
      rw [← ZMod.coe_unitOfCoprime β.val h]
      exact Units.isUnit _
    rwa [ZMod.natCast_zmod_val] at hu

/-- For `[NeZero k]` and `2 ≤ n`, the generalized Lempel map `lempelMap β` on `Fin n → ZMod k` is
surjective if and only if `β.val` is coprime to `k`. -/
theorem surjective_lempelMap_iff_coprime {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (β : ZMod k) :
    Surjective (lempelMap (k := k) (n := n) β) ↔ Nat.Coprime β.val k := by
  rw [← isUnit_zmod_iff_coprime]
  refine ⟨fun hsurj ↦ ?_, fun hβ y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hsurj (fun _ ↦ 1)
    have h0 := congrFun hx ⟨0, by omega⟩
    simp only [lempelMap_apply] at h0
    exact IsUnit.of_mul_eq_one _ h0
  · exact ⟨(lempelFiberEquiv (by omega) hβ y 0).1, (lempelFiberEquiv (by omega) hβ y 0).2⟩

/-- For `[NeZero k]` and `2 ≤ n`, every tuple `y : Fin (n - 1) → ZMod k` has exactly `k` preimages
under `lempelMap β` if and only if `β.val` is coprime to `k`. -/
theorem card_preimage_lempelMap_eq_iff_coprime {k n : ℕ} [NeZero k] (hn : 2 ≤ n) (β : ZMod k) :
    (∀ y : Fin (n - 1) → ZMod k, #{x : Fin n → ZMod k | lempelMap β x = y} = k) ↔
      Nat.Coprime β.val k := by
  refine ⟨fun hcard ↦ (surjective_lempelMap_iff_coprime hn β).mp fun y ↦ ?_, fun hcop y ↦ ?_⟩
  · have hpos : 0 < #{x : Fin n → ZMod k | lempelMap β x = y} := by
      rw [hcard y]; exact NeZero.pos k
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  · have hβ : IsUnit β := (isUnit_zmod_iff_coprime β).mpr hcop
    rw [← Fintype.card_subtype, ← Fintype.card_congr (lempelFiberEquiv (by omega) hβ y),
      ZMod.card]

end LempelHomomorphism

end Papers.arxiv_2507_02526
