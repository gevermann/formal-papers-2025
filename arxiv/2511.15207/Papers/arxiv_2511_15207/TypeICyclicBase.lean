module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofeng Guan, Gaojun Luo, Lan Luo,
   Yangyang Fei, Hong Wang, "Generalized Repetition Codes and Their Application to HARQ",
   arXiv:2511.15207 (v1), https://arxiv.org/abs/2511.15207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import Papers.arxiv_2511_15207.CyclicShift
public import Papers.arxiv_2511_15207.HierarchyDecoding
public import Papers.arxiv_2511_15207.SpectralSubcode

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.IrreducibleRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Shared Cyclic Shift, Irreducibility, and Distance Verification Tools

Reusable cyclic-shift, block-Singleton, parity-check polynomial irreducibility, and
`checkPolySteps` minimum-distance verification lemmas shared across cyclic, extended cyclic,
and quasi-cyclic Type-I GRC constructions (`arXiv:2511.15207v1`, Section IV.B).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2511_15207

/-- A nonzero polynomial of `natDegree = 0` over a field is a unit. -/
theorem isUnit_of_natDegree_eq_zero {F : Type*} [Field F] {p : F[X]}
    (hp : p ≠ 0) (hp0 : p.natDegree = 0) : IsUnit p :=
  eq_C_of_natDegree_eq_zero hp0 ▸
    isUnit_C.mpr (Ne.isUnit fun hc ↦ hp (by rw [eq_C_of_natDegree_eq_zero hp0, hc, map_zero]))

/-- Iterating `cyclicShiftAct` `s` times agrees with `permAct (TauCeti.cyclicShiftPerm n ^ s)`. -/
theorem permAct_cyclicShiftPerm_pow_eq_iterate {F : Type*} {n : ℕ} (s : ℕ) (c : Fin n → F) :
    permAct (TauCeti.cyclicShiftPerm n ^ s) c = (cyclicShiftAct^[s]) c := by
  induction s with
  | zero => ext i; simp
  | succ s ih =>
    ext i
    simp [Function.iterate_succ_apply', ← ih, pow_succ, permAct_apply, cyclicShiftAct_apply]

/-- Coordinate permutations preserve Hamming weight. -/
theorem hammingNorm_permAct {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (v : Fin n → F) : hammingNorm (permAct σ v) = hammingNorm v :=
  Finset.card_bij (fun i _ ↦ σ i)
    (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, σ.apply_symm_apply j⟩)

/-- Cyclic codes are closed under iterated left cyclic shifts `cyclicShiftAct^[s]`. -/
theorem cyclicShiftAct_iterate_mem {F : Type*} [Semiring F] {n : ℕ} [NeZero n]
    {C₀ : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsCyclicCode C₀) (s : ℕ)
    {v : Fin n → F} (hv : v ∈ C₀) : (cyclicShiftAct^[s]) v ∈ C₀ := by
  have hmem_pow : ∀ (k : ℕ) {w : Fin n → F}, w ∈ C₀ →
      ((TauCeti.cyclicShiftEquiv F n) ^ k) w ∈ C₀ := fun k ↦ by
    induction k with
    | zero => intro w hw; simpa using hw
    | succ k ih =>
      intro w hw; rw [pow_succ', mul_apply_eq_comp]
      have hcs : TauCeti.cyclicShiftEquiv F n (((TauCeti.cyclicShiftEquiv F n) ^ k) w) =
          TauCeti.cyclicShift F n (((TauCeti.cyclicShiftEquiv F n) ^ k) w) := by
        rw [TauCeti.cyclicShift_def]; rfl
      change TauCeti.cyclicShiftEquiv F n (((TauCeti.cyclicShiftEquiv F n) ^ k) w) ∈ C₀
      rw [hcs]; exact TauCeti.isCyclicCode_iff.mp hC _ (ih hw)
  have hact : ∀ w : Fin n → F, cyclicShiftAct w = ((TauCeti.cyclicShiftEquiv F n) ^ (n - 1)) w :=
    fun w ↦ (TauCeti.cyclicShiftEquiv F n).injective <| by
      have h1 : TauCeti.cyclicShiftEquiv F n (cyclicShiftAct w) = w := by
        rw [show TauCeti.cyclicShiftEquiv F n (cyclicShiftAct w) =
          TauCeti.cyclicShift F n (cyclicShiftAct w) by rw [TauCeti.cyclicShift_def]; rfl]
        exact cyclicShift_cyclicShiftAct w
      have h2 : TauCeti.cyclicShiftEquiv F n (((TauCeti.cyclicShiftEquiv F n) ^ (n - 1)) w) =
          w := by
        change ((TauCeti.cyclicShiftEquiv F n * (TauCeti.cyclicShiftEquiv F n) ^ (n - 1)) w) = w
        rw [← pow_succ', Nat.sub_add_cancel NeZero.one_le, TauCeti.cyclicShiftEquiv_pow_self]; rfl
      exact h1.trans h2.symm
  induction s with
  | zero => exact hv
  | succ s ih => rw [Function.iterate_succ_apply', hact]; exact hmem_pow _ ih

/-- Dimension and degree sum of a cyclic code given a factorization `g * h = X ^ n - 1`. -/
theorem finrank_cyclicCode_mul {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g h : F[X]} (hgh : g * h = X ^ n - 1) :
    Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g) = h.natDegree ∧
      g.natDegree + h.natDegree = n ∧ h ≠ 0 := by
  have hg0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨h, hgh.symm⟩
  have hh0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨g, ((mul_comm h g).trans hgh).symm⟩
  have hsum : g.natDegree + h.natDegree = n := by
    have hdeg := congrArg natDegree hgh
    rwa [natDegree_mul hg0 hh0, ← C_1, natDegree_X_pow_sub_C] at hdeg
  rw [TauCeti.finrank_cyclicCodeOfGenPoly ⟨h, hgh.symm⟩]; exact ⟨by omega, hsum, hh0⟩

/-- Nonzero codewords restrict to nonzero sub-block codewords for `0 < T.card`. -/
theorem subBlockWord_mem_ne {F : Type*} [Field F] {m n : ℕ}
    {C₀ : TauCeti.LinearCode F (Fin n)} (σ : Equiv.Perm (Fin n)) {c : Fin n → F}
    (hc : c ∈ C₀) (hc0 : c ≠ 0) {T : Finset (Fin m)} (hT : 0 < T.card) :
    let y : Fin (T.card * n) → F := fun idx ↦
      let p := finProdFinEquiv.symm idx
      permAct (σ ^ (T.orderEmbOfFin rfl p.1).1) c p.2
    y ∈ subBlockCodeFinset (regularTypeIGRC C₀ σ m) T ∧ y ≠ 0 := by
  intro y; refine ⟨mem_subBlockCodeFinset.mpr ⟨regularTypeIGRCMap F σ m c, ?_, fun s i ↦ ?_⟩, ?_⟩
  · rw [regularTypeIGRC_def]; exact Submodule.mem_map_of_mem hc
  · simp only [regularTypeIGRCMap_apply, y, Equiv.symm_apply_apply]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc0; intro hy0
    have hval := congrFun hy0
      (finProdFinEquiv (⟨0, hT⟩, (σ ^ (T.orderEmbOfFin rfl ⟨0, hT⟩).1).symm i₀))
    simp only [y, Equiv.symm_apply_apply, permAct_apply, Equiv.apply_symm_apply] at hval
    exact hi₀ hval

/-- Every nonempty `Finset` sub-block code of a nontrivial regular Type-I GRC is nontrivial. -/
theorem subBlockCodeFinset_ne_bot {F : Type*} [Field F] {m n : ℕ}
    {C₀ : TauCeti.LinearCode F (Fin n)} (hC : C₀ ≠ ⊥) (σ : Equiv.Perm (Fin n))
    {T : Finset (Fin m)} (hT : 0 < T.card) :
    subBlockCodeFinset (regularTypeIGRC C₀ σ m) T ≠ ⊥ := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  obtain ⟨hy, hy0⟩ := subBlockWord_mem_ne σ hc hc0 hT
  intro hbot; rw [hbot, Submodule.mem_bot] at hy; exact hy0 hy

/-- Upper bound on `subBlockMinDist` from a single codeword and `r`-element subset `T`. -/
theorem subBlockMinDist_le_of_mem {F : Type*} [Field F] [DecidableEq F]
    {m n r : ℕ} {C₀ : TauCeti.LinearCode F (Fin n)} (σ : Equiv.Perm (Fin n))
    {c : Fin n → F} (hc : c ∈ C₀) (hc0 : c ≠ 0) {T : Finset (Fin m)}
    (hT : T.card = r) (hr : 0 < r) :
    subBlockMinDist (regularTypeIGRC C₀ σ m) r ≤
      (Finset.univ.filter fun i : Fin n ↦ ∃ t ∈ T, permAct (σ ^ t.1) c i ≠ 0).card := by
  obtain ⟨hy, hy0⟩ := subBlockWord_mem_ne σ hc hc0 (by omega : 0 < T.card)
  refine (subBlockMinDist_le _ hT).trans ((blockMinDist_le_blockWeight hy hy0).trans_eq ?_)
  rw [blockWeight_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨T.orderEmbOfFin rfl s, T.orderEmbOfFin_mem rfl s, hs⟩, ?_⟩
  rintro ⟨t, ht, hne⟩
  let s : Fin T.card := (T.orderIsoOfFin rfl).symm ⟨t, ht⟩
  have hs_eq : T.orderEmbOfFin rfl s = t :=
    congrArg Subtype.val ((T.orderIsoOfFin rfl).apply_symm_apply ⟨t, ht⟩)
  exact ⟨s, hs_eq.symm ▸ hne⟩

/-- Explicit index shift formula for powers of `TauCeti.cyclicShiftPerm N`. -/
theorem cyclicShiftPerm_pow_val {N : ℕ} [NeZero N] (s : ℕ) (k : Fin N) :
    ((TauCeti.cyclicShiftPerm N ^ s) k : ℕ) = (k.1 + s) % N := by
  induction s with
  | zero => simp [Nat.mod_eq_of_lt k.2]
  | succ s ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih,
      Nat.mod_add_mod, Nat.add_assoc]

/-- Base Hamming distance bounds every `subBlockMinDist` of a regular Type-I GRC from below. -/
theorem hammingMinDist_le_subBlockMinDist_regularTypeIGRC
    {F : Type*} [Field F] [DecidableEq F] {m n r : ℕ}
    {C₀ : TauCeti.LinearCode F (Fin n)} (hC : C₀ ≠ ⊥) (σ : Equiv.Perm (Fin n))
    (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    (C₀ : Set (Fin n → F)).hammingMinDist ≤ subBlockMinDist (regularTypeIGRC C₀ σ m) r := by
  rw [le_subBlockMinDist_iff hrm]; intro T hT; have hT_pos : 0 < T.card := by omega
  rw [le_blockMinDist_iff_blockWeight (subBlockCodeFinset_ne_bot hC σ hT_pos)]
  intro y hy hy0
  rw [mem_subBlockCodeFinset] at hy; obtain ⟨w, hw, hwy⟩ := hy
  rw [mem_regularTypeIGRC] at hw; obtain ⟨c, hc, hwc⟩ := hw
  have hc0 : c ≠ 0 := fun hcz ↦ hy0 (by
    ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨s, i⟩
    rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
      ← hwy s i, congrFun (hwc _) i, hcz]; rfl)
  let s₀ : Fin T.card := ⟨0, hT_pos⟩
  have hsub : (Finset.univ.filter fun i : Fin n ↦
      permAct (σ ^ (T.orderEmbOfFin rfl s₀).1) c i ≠ 0) ⊆ Finset.univ.filter (fun i : Fin n ↦
        ∃ s : Fin T.card, y (finProdFinEquiv (s, i)) ≠ 0) := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₀, by
      rw [← hwy s₀ i, congrFun (hwc (T.orderEmbOfFin rfl s₀)) i]
      exact (Finset.mem_filter.mp hi).2⟩
  rw [blockWeight_def]
  exact ((hammingNorm_permAct _ c).symm ▸ Set.hammingMinDist_le_hammingNorm C₀.zero_mem hc
    hc0).trans (Finset.card_le_card hsub)

/-- Finset range filter cardinality equals `List.countP`. -/
theorem card_filter_range_eq_countP (n : ℕ) (P : ℕ → Bool) :
    ((Finset.range n).filter fun i ↦ P i = true).card = (List.range n).countP P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.countP_append]
    cases hP : P n
    · simp [hP, ih]
    · have hnm : n ∉ (Finset.range n).filter (fun i ↦ P i = true) :=
        fun hm ↦ (Finset.mem_range.mp (Finset.mem_filter.mp hm).1).ne rfl
      simp only [↓reduceIte, Finset.card_insert_of_notMem hnm, List.countP_cons_of_pos hP,
        List.countP_nil]; omega

/-- Convert a bounded list of shift indices into `Finset (Fin m)`. -/
def listToFinsetFin {m : ℕ} (ts : List ℕ) (hts_lt : ∀ t ∈ ts, t < m) : Finset (Fin m) :=
  ts.attach.toFinset.map
    ⟨fun x ↦ ⟨x.1, hts_lt x.1 x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩

/-- Cardinality of `listToFinsetFin` for a duplicate-free list equals `ts.length`. -/
theorem listToFinsetFin_card {m : ℕ} {ts : List ℕ} (hts_lt : ∀ t ∈ ts, t < m)
    (hts_nd : ts.Nodup) : (listToFinsetFin ts hts_lt).card = ts.length := by
  simp [listToFinsetFin, List.toFinset_card_of_nodup hts_nd.attach]

/-- Shift-orbit support cardinality expressed via `List.countP`. -/
theorem card_filter_shift_eq_countP {F : Type*} [Zero F] [DecidableEq F] {m n : ℕ}
    [NeZero n] {c : Fin n → F} (supp : ℕ → Bool) (hsupp : ∀ i : Fin n, c i ≠ 0 ↔ supp i.1 = true)
    (ts : List ℕ) (hts_lt : ∀ t ∈ ts, t < m) :
    (Finset.univ.filter fun i : Fin n ↦
      ∃ t ∈ listToFinsetFin ts hts_lt, permAct (TauCeti.cyclicShiftPerm n ^ t.1) c i ≠ 0).card =
      (List.range n).countP (fun i ↦ ts.any fun t ↦ supp ((i + t) % n)) := by
  rw [← card_filter_range_eq_countP]
  refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ ↦ Fin.ext) (fun k hk ↦ ?_)
  · obtain ⟨_, t, htT, hne⟩ := Finset.mem_filter.mp hi
    rw [permAct_apply, hsupp, cyclicShiftPerm_pow_val] at hne
    obtain ⟨⟨t₀, ht₀⟩, _, ht_eq⟩ := Finset.mem_map.mp htT
    have htv : t.1 = t₀ := congrArg (Fin.val : Fin m → ℕ) ht_eq.symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2,
      List.any_eq_true.mpr ⟨t₀, ht₀, htv ▸ hne⟩⟩
  · obtain ⟨hkn, hany⟩ := Finset.mem_filter.mp hk
    obtain ⟨t₀, ht₀, hst⟩ := List.any_eq_true.mp hany
    refine ⟨⟨k, Finset.mem_range.mp hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨t₀, hts_lt t₀ ht₀⟩, Finset.mem_map.mpr ⟨⟨t₀, ht₀⟩,
        List.mem_toFinset.mpr (List.mem_attach _ _), rfl⟩, ?_⟩, rfl⟩
    rwa [permAct_apply, hsupp, cyclicShiftPerm_pow_val]

/-- Computational upper bound on cyclic regular Type-I GRC `subBlockMinDist`. -/
theorem subBlockMinDist_cyclic_le_countP {F : Type*} [Field F] [DecidableEq F]
    {m n r : ℕ} [NeZero n] {C₀ : TauCeti.LinearCode F (Fin n)} {c : Fin n → F}
    (hc : c ∈ C₀) (hc0 : c ≠ 0) (supp : ℕ → Bool) (hsupp : ∀ i : Fin n, c i ≠ 0 ↔ supp i.1 = true)
    (ts : List ℕ) (hts_lt : ∀ t ∈ ts, t < m) (hts_nd : ts.Nodup) (hts_len : ts.length = r)
    (hr : 0 < r) :
    subBlockMinDist (regularTypeIGRC C₀ (TauCeti.cyclicShiftPerm n) m) r ≤
      (List.range n).countP (fun i ↦ ts.any fun t ↦ supp ((i + t) % n)) :=
  (subBlockMinDist_le_of_mem (TauCeti.cyclicShiftPerm n) hc hc0 (by
    simp [listToFinsetFin, List.toFinset_card_of_nodup hts_nd.attach, hts_len]) hr).trans_eq
    (card_filter_shift_eq_countP supp hsupp ts hts_lt)

/-- Construct the `r`-element prefix subset of `Fin m` for `r ≤ m`. -/
theorem finset_prefix_fin {m r : ℕ} (hrm : r ≤ m) :
    ∃ T₀ : Finset (Fin m), T₀.card = r ∧ ∀ t ∈ T₀, t.1 < r := by
  let f₀ : Fin r → Fin m := fun s ↦ ⟨s.1, lt_of_lt_of_le s.2 hrm⟩
  have hf₀ : Function.Injective f₀ := fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
  refine ⟨Finset.univ.image f₀, by rw [Finset.card_image_of_injective _ hf₀, Finset.card_fin], ?_⟩
  intro t ht; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht; exact s.2

/-- Singleton-type upper bound on `subBlockMinDist` from an embedded cyclic orbit. -/
theorem subBlockMinDist_le_singleton_of_emb
    {F : Type*} [Field F] [DecidableEq F] {m n N : ℕ} [NeZero n]
    {C₀ : TauCeti.LinearCode F (Fin N)} (σ : Equiv.Perm (Fin N))
    (emb : Fin n → Fin N) (hemb : Function.Injective emb)
    (hshift : ∀ i : Fin n, σ (emb i) = emb (TauCeti.cyclicShiftPerm n i))
    (hkn : Module.finrank F C₀ ≤ n) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    subBlockMinDist (regularTypeIGRC C₀ σ m) r ≤ N - Module.finrank F C₀ + r := by
  obtain ⟨T₀, hT₀_card, hT₀_lt⟩ := finset_prefix_fin hrm
  by_cases hrk : Module.finrank F C₀ ≤ r
  · have hle1 := subBlockMinDist_le (regularTypeIGRC C₀ σ m) hT₀_card
    have hle2 := blockMinDist_le_card (m := T₀.card) (n := N)
      (subBlockCodeFinset (regularTypeIGRC C₀ σ m) T₀ : Set (Fin (T₀.card * N) → F))
    omega
  · push Not at hrk
    let k := Module.finrank F C₀
    let res : C₀ →ₗ[F] (Fin (k - 1) → F) :=
      { toFun := fun c i ↦ c.1 (emb ⟨i.1, by omega⟩)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hnot_inj : ¬ Function.Injective res := fun hinj ↦ by
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle; omega
    rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
    obtain ⟨⟨c, hc⟩, hres0, hc_sub_ne⟩ := hnot_inj
    have hc0 : c ≠ 0 := fun h0 ↦ hc_sub_ne (Subtype.ext h0)
    have hpow_emb : ∀ (s : ℕ) (i : Fin n), (σ ^ s) (emb i) =
        emb ((TauCeti.cyclicShiftPerm n ^ s) i) := fun s ↦ by
      induction s with
      | zero => intro _; rfl
      | succ s ih =>
        intro i; rw [pow_succ', Equiv.Perm.mul_apply, ih, hshift, pow_succ', Equiv.Perm.mul_apply]
    let fZ : Fin (k - r) → Fin N := fun t ↦ emb ⟨t.1, by omega⟩
    have hfZ : Function.Injective fZ := fun _ _ h ↦
      Fin.ext (congrArg (Fin.val : Fin n → ℕ) (hemb h))
    have hZ_card : (Finset.univ.image fZ).card = k - r := by
      rw [Finset.card_image_of_injective _ hfZ, Finset.card_fin]
    have hdisj : Disjoint (Finset.univ.image fZ) (Finset.univ.filter fun idx : Fin N ↦
        ∃ t ∈ T₀, permAct (σ ^ t.1) c idx ≠ 0) := by
      rw [Finset.disjoint_left]; intro idx hZ hW
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hZ
      obtain ⟨_, t, htT, hne⟩ := Finset.mem_filter.mp hW
      have ht_lt := hT₀_lt t htT; have hu_lt := u.2; have hsum_lt : u.1 + t.1 < n := by omega
      apply hne; dsimp only [fZ]; rw [permAct_apply, hpow_emb]
      have hfin : (TauCeti.cyclicShiftPerm n ^ t.1) ⟨u.1, by omega⟩ = ⟨u.1 + t.1, hsum_lt⟩ :=
        Fin.ext ((cyclicShiftPerm_pow_val t.1 _).trans (Nat.mod_eq_of_lt hsum_lt))
      rw [hfin]; exact congrFun hres0 ⟨u.1 + t.1, by omega⟩
    have hunion := Finset.card_union_of_disjoint hdisj
    have hle_N : ((Finset.univ.image fZ) ∪ Finset.univ.filter fun idx : Fin N ↦
        ∃ t ∈ T₀, permAct (σ ^ t.1) c idx ≠ 0).card ≤ N :=
      (Finset.card_le_univ _).trans_eq (Finset.card_fin N)
    have hk_le_N : k ≤ N := hkn.trans (by simpa using Fintype.card_le_of_injective emb hemb)
    exact (subBlockMinDist_le_of_mem σ hc hc0 hT₀_card (by omega)).trans (by omega)


/-- Irreducibility criterion for factors of `X ^ N - 1` via coprimality with `X^gcd - 1`. -/
theorem irreducible_of_dvd_X_pow_sub_one {F : Type*} [Field F] [Fintype F]
    {N : ℕ} (hN : 0 < N) {f : F[X]} (hdvd : f ∣ X ^ N - 1) (hf_pos : 0 < f.natDegree)
    (hcop : ∀ d : ℕ, 1 ≤ d → d < f.natDegree →
      IsCoprime f (X ^ Nat.gcd N (Fintype.card F ^ d - 1) - 1)) :
    Irreducible f := by
  have hNz : NeZero N := ⟨hN.ne'⟩
  have hf0 : f ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hdvd
  obtain ⟨p, hp_irr, hpf⟩ := exists_irreducible_of_natDegree_pos hf_pos
  have hp_pos : 0 < p.natDegree := hp_irr.natDegree_pos
  let _ : Fact (Irreducible p) := ⟨hp_irr⟩
  let pb := AdjoinRoot.powerBasis hp_irr.ne_zero
  let _ : Fintype (AdjoinRoot p) := Module.fintypeOfFintype pb.basis
  have hcard : Fintype.card (AdjoinRoot p) = Fintype.card F ^ p.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F) (V := AdjoinRoot p), pb.finrank,
      AdjoinRoot.powerBasis_dim]
  let α : AdjoinRoot p := AdjoinRoot.root p
  obtain ⟨Q, hQ⟩ := dvd_trans hpf hdvd
  have hαN : α ^ N = 1 := sub_eq_zero.mp (by
    have hmk := congrArg (AdjoinRoot.mk p) hQ
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, map_one, map_mul, AdjoinRoot.mk_self, zero_mul] at hmk)
  have hα0 : α ≠ 0 := fun h0 ↦ zero_ne_one ((zero_pow hN.ne').symm.trans (h0 ▸ hαN))
  let g := Nat.gcd N (Fintype.card F ^ p.natDegree - 1)
  have hαg : α ^ g = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hαN)
    (hcard ▸ orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one α hα0)))
  have hp_dvd_g : p ∣ X ^ g - 1 := AdjoinRoot.mk_eq_zero.mp (by
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, show AdjoinRoot.root p ^ g = 1 from hαg,
      sub_self])
  have hdeg_le := natDegree_le_of_dvd hpf hf0
  have hdeg_eq : p.natDegree = f.natDegree := by
    by_contra hne
    exact hp_irr.not_isUnit ((hcop p.natDegree hp_pos (by omega)).isUnit_of_dvd' hpf hp_dvd_g)
  obtain ⟨u, rfl⟩ := hpf
  have hu_deg : u.natDegree = 0 := by
    have := natDegree_mul hp_irr.ne_zero (right_ne_zero_of_mul hf0); omega
  have hu_unit := isUnit_of_natDegree_eq_zero (right_ne_zero_of_mul hf0) hu_deg
  exact Associated.irreducible ⟨hu_unit.unit, by simp⟩ hp_irr

private lemma isCoprime_X_sub_one_of_eval_one_ne_zero {F : Type*} [Field F] {f : F[X]}
    (hf1 : f.eval 1 ≠ 0) : IsCoprime f (X - 1) :=
  C_1 (R := F) ▸ ((irreducible_X_sub_C (1 : F)).coprime_iff_not_dvd.mpr
    (mt dvd_iff_isRoot.mp hf1)).symm

/-- Prime-length irreducibility criterion for divisors of `X ^ N - 1`. -/
theorem irreducible_of_dvd_X_pow_sub_one_prime {F : Type*} [Field F] [Fintype F]
    {N : ℕ} (hN : Nat.Prime N) {f : F[X]} (hdvd : f ∣ X ^ N - 1)
    (hf1 : f.eval 1 ≠ 0) (hf_pos : 0 < f.natDegree)
    (hord : ∀ d : ℕ, 1 ≤ d → d < f.natDegree → ¬ (N ∣ Fintype.card F ^ d - 1)) :
    Irreducible f :=
  irreducible_of_dvd_X_pow_sub_one hN.pos hdvd hf_pos fun d hd1 hlt ↦ by
    rw [(hN.coprime_iff_not_dvd.mpr (hord d hd1 hlt)).gcd_eq_one, pow_one]
    exact isCoprime_X_sub_one_of_eval_one_ne_zero hf1

/-- Factor and `kappaDeg` bounds for an irreducible polynomial of degree `≥ 2`. -/
theorem atMostOneLinearFactor_and_kappaDeg_of_irreducible {F : Type*} [Field F] {h : F[X]}
    (hh_irr : Irreducible h) (hh2 : 2 ≤ h.natDegree) :
    AtMostOneLinearFactor h ∧ HasIrredFactorDegGeTwo h ∧ kappaDeg h = h.natDegree := by
  have hno_lin : ∀ p : F[X], p.Monic → p.natDegree = 1 → ¬ (p ∣ h) := fun p hp hp1 hph ↦ by
    rcases hh_irr.dvd_iff.mp hph with hu | hassoc
    · have := natDegree_eq_zero_of_isUnit hu; omega
    · have := natDegree_le_of_dvd hassoc.dvd hp.ne_zero; omega
  have hirr_h := hasIrredFactorDegGeTwo_iff.mpr ⟨h, hh_irr, dvd_rfl, hh2⟩
  refine ⟨atMostOneLinearFactor_iff.mpr fun p _ hp _ hp1 _ hph _ ↦ absurd hph (hno_lin p hp hp1),
    hirr_h, le_antisymm (kappaDeg_le_of_dvd hh_irr dvd_rfl hh2) ?_⟩
  obtain ⟨q, hq_irr, hqh, _, hq_eq⟩ := exists_irred_dvd_natDegree_eq_kappaDeg hirr_h
  rcases hh_irr.dvd_iff.mp hqh with hu | hassoc
  · exact absurd hu hq_irr.not_isUnit
  · rw [← hq_eq]; exact natDegree_le_of_dvd hassoc.dvd hq_irr.ne_zero

/-- Factor and `kappaDeg` bounds for `(X - C α) * q` with `q` irreducible of degree `≥ 2`. -/
theorem atMostOneLinearFactor_and_kappaDeg_of_linear_mul_irreducible
    {F : Type*} [Field F] {q : F[X]} (α : F) (hq_irr : Irreducible q) (hq2 : 2 ≤ q.natDegree) :
    AtMostOneLinearFactor ((X - C α) * q) ∧
      HasIrredFactorDegGeTwo ((X - C α) * q) ∧
      kappaDeg ((X - C α) * q) = q.natDegree := by
  have hX_mon : (X - C α).Monic := monic_X_sub_C α
  have hX_deg : (X - C α).natDegree = 1 := natDegree_X_sub_C α
  have hnot_dvd_q : ∀ p : F[X], p.Monic → p.natDegree = 1 → ¬ (p ∣ q) := fun p hp hp1 hpq ↦ by
    rcases hq_irr.dvd_iff.mp hpq with hu | hassoc
    · have := natDegree_eq_zero_of_isUnit hu; omega
    · have := natDegree_le_of_dvd hassoc.dvd hp.ne_zero; omega
  have heq_lin : ∀ p : F[X], p.Monic → p.natDegree = 1 → p ∣ (X - C α) * q → p = X - C α := by
    intro p hp_mon hp1 hdvd
    have hp_deg1 : p = X - C (-p.coeff 0) := by
      ext m; rcases m with _ | _ | m
      · simp
      · have hlc := hp_mon.leadingCoeff; rw [leadingCoeff, hp1] at hlc; simp [hlc]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m + 2)]; simp [coeff_X]
    have hp_irr : Irreducible p := hp_deg1 ▸ irreducible_X_sub_C (-p.coeff 0)
    obtain ⟨u, hu⟩ := (hp_irr.prime.dvd_or_dvd hdvd).resolve_right (hnot_dvd_q p hp_mon hp1)
    have hu_deg : u.natDegree = 0 := by
      have hmul := congrArg natDegree hu
      rw [hX_deg, natDegree_mul hp_mon.ne_zero (right_ne_zero_of_mul (hu ▸ hX_mon.ne_zero)),
        hp1] at hmul; omega
    have huC := eq_C_of_natDegree_eq_zero hu_deg
    have hlc := congrArg leadingCoeff hu
    rw [hX_mon.leadingCoeff, huC, mul_comm, leadingCoeff_mul, leadingCoeff_C,
      hp_mon.leadingCoeff, mul_one] at hlc
    rw [hu, huC, ← hlc, map_one, mul_one]
  have hirr_h : HasIrredFactorDegGeTwo ((X - C α) * q) :=
    hasIrredFactorDegGeTwo_iff.mpr ⟨q, hq_irr, dvd_mul_left q (X - C α), hq2⟩
  refine ⟨atMostOneLinearFactor_iff.mpr fun p₁ p₂ hp₁ hp₂ hd₁ hd₂ hdvd₁ hdvd₂ ↦ ?_, hirr_h, ?_⟩
  · have h1 := heq_lin p₁ hp₁ hd₁ hdvd₁
    refine ⟨h1.trans (heq_lin p₂ hp₂ hd₂ hdvd₂).symm, fun hsq ↦
      hnot_dvd_q (X - C α) hX_mon hX_deg ?_⟩
    rw [h1, sq] at hsq; exact (mul_dvd_mul_iff_left hX_mon.ne_zero).mp hsq
  · obtain ⟨p, hp_irr, hpdvd, _, hp_eq⟩ := exists_irred_dvd_natDegree_eq_kappaDeg hirr_h
    apply le_antisymm (kappaDeg_le_of_dvd hq_irr (dvd_mul_left q _) hq2)
    have hp_ndvd_X : ¬ (p ∣ X - C α) := fun hd ↦ by
      have := natDegree_le_of_dvd hd hX_mon.ne_zero; omega
    rcases hq_irr.dvd_iff.mp ((hp_irr.prime.dvd_or_dvd hpdvd).resolve_left hp_ndvd_X) with
      hu | hassoc
    · exact absurd hu hp_irr.not_isUnit
    · rw [← hp_eq]; exact natDegree_le_of_dvd hassoc.dvd hp_irr.ne_zero

/-- Even natural-number casts vanish in `(ZMod 2)[X]`. -/
theorem zmod2_poly_zero_of_even :
    (2 : (ZMod 2)[X]) = 0 ∧ (4 : (ZMod 2)[X]) = 0 ∧ (6 : (ZMod 2)[X]) = 0 ∧
      (8 : (ZMod 2)[X]) = 0 ∧ (10 : (ZMod 2)[X]) = 0 ∧ (12 : (ZMod 2)[X]) = 0 ∧
      (14 : (ZMod 2)[X]) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [← C_ofNat]; exact map_zero C)

/-- Linear-feedback shift step modulo a monic polynomial represented by its low coefficients. -/
@[expose]
def polyStep {F : Type*} [Ring F] {m : ℕ} [NeZero m]
    (fLow : Fin m → F) (r : Fin m → F) : Fin m → F :=
  fun i ↦ (if h : 0 < i.1 then r ⟨i.1 - 1, by omega⟩ else 0) -
    r ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ * fLow i

/-- Computational lower bound checker for minimum Hamming distance of a cyclic code. -/
@[expose]
def checkPolySteps {F : Type*} [Ring F] [DecidableEq F] (m steps d : ℕ) [NeZero m]
    (fLow : Fin m → F) : Bool :=
  (List.range steps).all fun s ↦
    decide (d ≤ 1 + (List.range m).countP fun k ↦
      if hk : k < m then decide (((polyStep fLow)^[s] (fun j ↦ -fLow j)) ⟨k, hk⟩ ≠ 0) else false)

/-- Divisibility invariant maintained by `polyStep` iterations. -/
theorem polyStep_dvd_X_pow_sub {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {f : F[X]} (hf_mon : f.Monic) (hf_deg : f.natDegree = m)
    {fLow : Fin m → F} (hfLow : ∀ i : Fin m, f.coeff i.1 = fLow i) (s : ℕ) :
    f ∣ X ^ (m + s) - TauCeti.codewordToPoly ((polyStep fLow)^[s] (fun j ↦ -fLow j)) := by
  have hm_pos : 0 < m := NeZero.pos m
  have hf_eq : f = X ^ m + TauCeti.codewordToPoly fLow := by
    ext k; rw [coeff_add, coeff_X_pow]
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, zero_add,
        TauCeti.coeff_codewordToPoly fLow ⟨k, hlt⟩]; exact hfLow ⟨k, hlt⟩
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        coeff_eq_zero_of_natDegree_lt (TauCeti.natDegree_codewordToPoly_lt fLow), add_zero,
        ← hf_deg]; exact hf_mon.leadingCoeff
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne', zero_add,
        coeff_eq_zero_of_natDegree_lt (hf_deg ▸ hgt),
        coeff_eq_zero_of_natDegree_lt ((TauCeti.natDegree_codewordToPoly_lt fLow).trans hgt)]
  induction s with
  | zero =>
    rw [Nat.add_zero, Function.iterate_zero_apply,
      show TauCeti.codewordToPoly (fun j ↦ -fLow j) = -TauCeti.codewordToPoly fLow from
        map_neg _ fLow, sub_neg_eq_add, ← hf_eq]
  | succ s ih =>
    let r := (polyStep fLow)^[s] (fun j ↦ -fLow j)
    let a : F := r ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
    have hstep_poly : TauCeti.codewordToPoly (polyStep fLow r) =
        X * TauCeti.codewordToPoly r - C a * f := by
      ext k; rw [hf_eq, mul_add, ← sub_sub, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul,
        coeff_X_pow]
      rcases lt_trichotomy k m with hlt | rfl | hgt
      · rw [TauCeti.coeff_codewordToPoly (polyStep fLow r) ⟨k, hlt⟩,
          TauCeti.coeff_codewordToPoly fLow ⟨k, hlt⟩,
          ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, mul_zero, sub_zero, polyStep]
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp [a]
        · have hxc : (X * TauCeti.codewordToPoly r).coeff k = r ⟨k - 1, by omega⟩ := by
            conv_lhs => rw [(Nat.sub_add_cancel hk_pos).symm, coeff_X_mul]
            exact TauCeti.coeff_codewordToPoly r ⟨k - 1, by omega⟩
          simp [hk_pos, hxc, a]
      · rw [coeff_eq_zero_of_natDegree_lt (TauCeti.natDegree_codewordToPoly_lt _),
          coeff_eq_zero_of_natDegree_lt (TauCeti.natDegree_codewordToPoly_lt _), mul_zero,
          sub_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
        have hc := coeff_X_mul (TauCeti.codewordToPoly r) (k - 1)
        rw [Nat.sub_add_cancel hm_pos,
          TauCeti.coeff_codewordToPoly r ⟨k - 1, Nat.sub_lt hm_pos Nat.one_pos⟩] at hc
        rw [hc, sub_self]
      · have hxr_lt : (X * TauCeti.codewordToPoly r).natDegree < k := by
          by_cases hr0 : TauCeti.codewordToPoly r = 0
          · simp [hr0]; omega
          · rw [natDegree_mul X_ne_zero hr0, natDegree_X]
            have := TauCeti.natDegree_codewordToPoly_lt r; omega
        rw [coeff_eq_zero_of_natDegree_lt ((TauCeti.natDegree_codewordToPoly_lt _).trans hgt),
          coeff_eq_zero_of_natDegree_lt hxr_lt,
          ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne',
          coeff_eq_zero_of_natDegree_lt ((TauCeti.natDegree_codewordToPoly_lt _).trans hgt)]; ring
    rw [Function.iterate_succ_apply', show X ^ (m + (s + 1)) -
      TauCeti.codewordToPoly (polyStep fLow r) =
      X * (X ^ (m + s) - TauCeti.codewordToPoly r) + C a * f by
        rw [hstep_poly, ← Nat.add_assoc, pow_succ']; ring]
    exact dvd_add (dvd_mul_of_dvd_right ih X) (dvd_mul_left f (C a))

/-- Existence of a cyclic shift with at most one nonzero high coordinate above `m`. -/
theorem exists_shift_high_le_one {F : Type*} [Zero F] [DecidableEq F] {m n : ℕ} [NeZero n]
    (hmn : m < n) {c : Fin n → F} (hlt : (n - m) * hammingNorm c < 2 * n) :
    ∃ s : Fin n, (Finset.univ.filter fun i : Fin n ↦
      m ≤ i.1 ∧ permAct (TauCeti.cyclicShiftPerm n ^ s.1) c i ≠ 0).card ≤ 1 := by
  let H : Fin n → Finset (Fin n) := fun s ↦
    Finset.univ.filter fun i : Fin n ↦ m ≤ i.1 ∧ permAct (TauCeti.cyclicShiftPerm n ^ s.1) c i ≠ 0
  have hinner : ∀ i : Fin n, (∑ s : Fin n,
      if m ≤ i.1 ∧ permAct (TauCeti.cyclicShiftPerm n ^ s.1) c i ≠ 0 then 1 else 0) =
      if m ≤ i.1 then hammingNorm c else 0 := fun i ↦ by
    by_cases hmi : m ≤ i.1
    · simp only [hmi, true_and, ↓reduceIte, ← Finset.sum_filter, ← Finset.card_eq_sum_ones,
        permAct_apply]
      let φ : Fin n → Fin n := fun s ↦ (TauCeti.cyclicShiftPerm n ^ s.1) i
      have hφ_inj : Function.Injective φ := fun s₁ s₂ heq ↦ by
        have hv := congrArg (Fin.val : Fin n → ℕ) heq
        rw [cyclicShiftPerm_pow_val, cyclicShiftPerm_pow_val] at hv
        have hmod := Nat.ModEq.add_left_cancel' i.1 hv
        rwa [Nat.ModEq, Nat.mod_eq_of_lt s₁.2, Nat.mod_eq_of_lt s₂.2, ← Fin.ext_iff] at hmod
      obtain ⟨_, hφ_surj⟩ := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, rfl⟩
      exact Finset.card_bij (fun s _ ↦ φ s)
        (fun _ hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ _ _ h ↦ hφ_inj h) (fun j hj ↦ by
          obtain ⟨s, hs⟩ := hφ_surj j
          exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by change c (φ s) ≠ 0; rw [hs]; exact (Finset.mem_filter.mp hj).2⟩, hs⟩)
    · simp [hmi]
  have hsum : ∑ s : Fin n, (H s).card = (n - m) * hammingNorm c := by
    simp only [H, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]; simp only [hinner, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1; let ψ : Fin (n - m) → Fin n := fun t ↦ ⟨m + t.1, by omega⟩
    have hψ : Function.Injective ψ := fun _ _ h ↦ Fin.ext (by
      have hv := congrArg (Fin.val : Fin n → ℕ) h; dsimp only [ψ] at hv; omega)
    have heq : (Finset.univ.filter fun i : Fin n ↦ m ≤ i.1) = Finset.univ.image ψ := by
      ext i; simp only [ψ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.1 - m, by omega⟩, Fin.ext (by dsimp; omega)⟩,
        fun ⟨t, ht⟩ ↦ ht ▸ Nat.le_add_right m t.1⟩
    rw [heq, Finset.card_image_of_injective _ hψ, Finset.card_fin]
  by_contra hall; push Not at hall
  have h2 : ∑ _ : Fin n, 2 ≤ ∑ s : Fin n, (H s).card := Finset.sum_le_sum fun s _ ↦ hall s
  have hge : 2 * n ≤ ∑ s : Fin n, (H s).card := by simpa [Nat.mul_comm] using h2
  omega

/-- Hamming weight lower bound from `checkPolySteps`. -/
theorem le_hammingNorm_of_checkPolySteps {F : Type*} [Field F] [DecidableEq F]
    {m n d : ℕ} [NeZero m] [NeZero n] (hmn : m < n)
    {f : F[X]} (hf_mon : f.Monic) (hf_deg : f.natDegree = m) (hfdvd : f ∣ X ^ n - 1)
    {fLow : Fin m → F} (hfLow : ∀ i : Fin m, f.coeff i.1 = fLow i)
    (hchk : checkPolySteps m (n - m) d fLow = true)
    {c : Fin n → F} (hc : c ∈ TauCeti.cyclicCodeOfGenPoly n f) (hc0 : c ≠ 0)
    (hlt : (n - m) * hammingNorm c < 2 * n) :
    d ≤ hammingNorm c := by
  obtain ⟨s, hs_le⟩ := exists_shift_high_le_one hmn hlt
  let c' := permAct (TauCeti.cyclicShiftPerm n ^ s.1) c
  have hc'_mem : c' ∈ TauCeti.cyclicCodeOfGenPoly n f := by
    dsimp only [c']; rw [permAct_cyclicShiftPerm_pow_eq_iterate]
    exact cyclicShiftAct_iterate_mem (TauCeti.isCyclicCode_cyclicCodeOfGenPoly hfdvd) s.1 hc
  have hc'_wt : hammingNorm c' = hammingNorm c := hammingNorm_permAct _ c
  have hc'0 : c' ≠ 0 := fun h0 ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc0
    have hpos : 0 < hammingNorm c := Finset.card_pos.mpr
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    have : hammingNorm c' = 0 := by simp [hammingNorm, h0]
    omega
  have hcp'0 : TauCeti.codewordToPoly c' ≠ 0 :=
    fun h0 ↦ hc'0 (TauCeti.codewordToPoly_injective (h0.trans (map_zero _).symm))
  have hfdvd_c' := TauCeti.mem_cyclicCodeOfGenPoly.mp hc'_mem
  let H := Finset.univ.filter fun i : Fin n ↦ m ≤ i.1 ∧ c' i ≠ 0
  have hH_pos : 0 < H.card := by
    by_contra h0
    have hH_emp : H = ∅ := Finset.card_eq_zero.mp (by omega)
    have hdeg_lt : (TauCeti.codewordToPoly c').natDegree < m := by
      by_contra hge
      let j₀ : Fin n := ⟨(TauCeti.codewordToPoly c').natDegree,
        TauCeti.natDegree_codewordToPoly_lt c'⟩
      have hlc_ne : c' j₀ ≠ 0 := (TauCeti.coeff_codewordToPoly c' j₀) ▸
        leadingCoeff_ne_zero.mpr hcp'0
      have hj₀_mem : j₀ ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [j₀]; omega,
        hlc_ne⟩
      rw [hH_emp] at hj₀_mem; exact Finset.notMem_empty _ hj₀_mem
    have hle := natDegree_le_of_dvd hfdvd_c' hcp'0; omega
  have hH1 : H.card = 1 := by have : H.card ≤ 1 := hs_le; omega
  obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hH1
  obtain ⟨hmj, hcj_ne⟩ := (Finset.mem_filter.mp (hj_eq ▸ Finset.mem_singleton_self j)).2
  let t : ℕ := j.1 - m
  let u : Fin m → F := (polyStep fLow)^[t] (fun i ↦ -fLow i)
  have hdvd_rem : f ∣ X ^ j.1 - TauCeti.codewordToPoly u := by
    simpa [show m + t = j.1 by omega] using polyStep_dvd_X_pow_sub hf_mon hf_deg hfLow t
  let D : F[X] := C (c' j)⁻¹ * TauCeti.codewordToPoly c' - (X ^ j.1 - TauCeti.codewordToPoly u)
  have hf_dvd_D : f ∣ D := dvd_sub (dvd_mul_of_dvd_right hfdvd_c' _) hdvd_rem
  have hD_high : ∀ k : ℕ, m ≤ k → D.coeff k = 0 := fun k hmk ↦ by
    dsimp only [D]
    rw [coeff_sub, coeff_sub, coeff_C_mul, coeff_X_pow,
      coeff_eq_zero_of_natDegree_lt ((TauCeti.natDegree_codewordToPoly_lt u).trans_le hmk),
      sub_zero]
    rcases lt_or_ge k n with hkn | hkn
    · rw [TauCeti.coeff_codewordToPoly c' ⟨k, hkn⟩]
      by_cases hkj : k = j.1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkj h),
          show (⟨k, hkn⟩ : Fin n) = j from Fin.ext hkj, inv_mul_cancel₀ hcj_ne, sub_self]
      · have hck0 : c' ⟨k, hkn⟩ = 0 := by
          by_contra hne
          have hm : (⟨k, hkn⟩ : Fin n) ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk, hne⟩
          rw [hj_eq, Finset.mem_singleton] at hm; exact hkj (congrArg Fin.val hm)
        rw [hck0, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hkj, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt ((TauCeti.natDegree_codewordToPoly_lt c').trans_le hkn),
        mul_zero, ite_eq_right_iff.mpr (fun h ↦ by omega), sub_self]
  have hD0 : D = 0 := by
    by_contra hD_ne
    exact leadingCoeff_ne_zero.mpr hD_ne (hD_high _ (hf_deg ▸ natDegree_le_of_dvd hf_dvd_D hD_ne))
  have hlow_iff : ∀ i : Fin m, c' ⟨i.1, lt_trans i.2 hmn⟩ ≠ 0 ↔ u i ≠ 0 := fun i ↦ by
    have hc_eq := congrArg (fun p : F[X] ↦ p.coeff i.1) hD0
    dsimp only [D] at hc_eq
    rw [coeff_sub, coeff_sub, coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega),
      TauCeti.coeff_codewordToPoly c' ⟨i.1, lt_trans i.2 hmn⟩,
      TauCeti.coeff_codewordToPoly u i, zero_sub, sub_neg_eq_add, coeff_zero] at hc_eq
    exact ⟨fun hci hu0 ↦ mul_ne_zero (inv_ne_zero hcj_ne) hci (by rwa [hu0, add_zero] at hc_eq),
      fun hui hci0 ↦ hui (by rwa [hci0, mul_zero, zero_add] at hc_eq)⟩
  have hwt_eq : hammingNorm c' = 1 + (List.range m).countP (fun k ↦
      if hk : k < m then decide (u ⟨k, hk⟩ ≠ 0) else false) := by
    rw [← card_filter_range_eq_countP, hammingNorm]
    have hsplit : (Finset.univ.filter fun i : Fin n ↦ c' i ≠ 0) =
        H ∪ Finset.univ.filter (fun i : Fin n ↦ i.1 < m ∧ c' i ≠ 0) := by
      ext i; simp only [H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hm : m ≤ i.1
      · simp [hm, not_lt.mpr hm]
      · simp [hm, Nat.lt_of_not_le hm]
    have hdisj : Disjoint H (Finset.univ.filter fun i : Fin n ↦ i.1 < m ∧ c' i ≠ 0) :=
      Finset.disjoint_left.mpr fun _ hi1 hi2 ↦ by
        have := (Finset.mem_filter.mp hi1).2.1; have := (Finset.mem_filter.mp hi2).2.1; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hj_eq, Finset.card_singleton]; congr 1
    refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ ↦ Fin.ext) (fun k hk ↦ ?_)
    · obtain ⟨him, hci⟩ := (Finset.mem_filter.mp hi).2
      simp [him, (hlow_iff ⟨i.1, him⟩).mp hci]
    · obtain ⟨hkm, hdec⟩ := Finset.mem_filter.mp hk
      have hk_lt : k < m := Finset.mem_range.mp hkm
      simp only [hk_lt, ↓reduceDIte, decide_eq_true_eq] at hdec
      exact ⟨⟨k, lt_trans hk_lt hmn⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hk_lt, (hlow_iff ⟨k, hk_lt⟩).mpr hdec⟩, rfl⟩
  have hbound := of_decide_eq_true (List.all_eq_true.mp hchk t (List.mem_range.mpr (by omega)))
  dsimp only [u] at hwt_eq; omega

/-- Minimum Hamming distance lower bound for a cyclic code from `checkPolySteps`. -/
theorem le_hammingMinDist_of_checkPolySteps {F : Type*} [Field F] [DecidableEq F]
    {m n d : ℕ} [NeZero m] [NeZero n] (hmn : m < n) (hd : (n - m) * (d - 1) < 2 * n)
    {f : F[X]} (hf_mon : f.Monic) (hf_deg : f.natDegree = m) (hfdvd : f ∣ X ^ n - 1)
    {fLow : Fin m → F} (hfLow : ∀ i : Fin m, f.coeff i.1 = fLow i)
    (hchk : checkPolySteps m (n - m) d fLow = true) :
    d ≤ (TauCeti.cyclicCodeOfGenPoly n f : Set (Fin n → F)).hammingMinDist := by
  have hfin : Module.finrank F (TauCeti.cyclicCodeOfGenPoly n f) = n - m := by
    rw [TauCeti.finrank_cyclicCodeOfGenPoly hfdvd, hf_deg]
  have hC_ne : TauCeti.cyclicCodeOfGenPoly n f ≠ ⊥ := fun hbot ↦ by
    have := Submodule.finrank_eq_zero.mpr hbot; omega
  obtain ⟨w₀, hw₀, hw₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
  rw [Set.le_hammingMinDist_iff ⟨0, Submodule.zero_mem _, w₀, hw₀, hw₀0.symm⟩]
  intro x₁ hx₁ x₂ hx₂ hne
  rw [show hammingDist x₁ x₂ = hammingNorm (x₁ - x₂) by
    simp [hammingDist, hammingNorm, sub_ne_zero]]
  by_contra hlt
  have hge := le_hammingNorm_of_checkPolySteps hmn hf_mon hf_deg hfdvd hfLow hchk
    (Submodule.sub_mem _ hx₁ hx₂) (sub_ne_zero.mpr hne)
    (lt_of_le_of_lt (Nat.mul_le_mul_left (n - m) (by omega)) hd)
  omega

/-- Standard parameters of the generator polynomial codeword in `cyclicCodeOfGenPoly`. -/
theorem genPoly_codeword_props {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (hmn : m < n) {g : F[X]} (hg_deg : g.natDegree = m) (gC : ℕ → F)
    (hgC : ∀ k : ℕ, g.coeff k = gC k) (hm1 : gC m = 1) (h0 : gC 0 ≠ 0) :
    let c₀ : Fin n → F := TauCeti.polyToCodeword n g
    g.Monic ∧ c₀ ∈ TauCeti.cyclicCodeOfGenPoly n g ∧ c₀ ≠ 0 ∧
      (∀ i : Fin n, c₀ i ≠ 0 ↔ decide (gC i.1 ≠ 0) = true) ∧
      hammingNorm c₀ = (List.range n).countP (fun k ↦ decide (gC k ≠ 0)) ∧
      ∑ i : Fin n, c₀ i = g.eval 1 := by
  intro c₀
  have hg_mon : g.Monic := by rw [Monic, leadingCoeff, hg_deg, hgC, hm1]
  have hc₀_mem : c₀ ∈ TauCeti.cyclicCodeOfGenPoly n g :=
    TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
      (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (hg_deg ▸ hmn))) dvd_rfl
  have hc₀_val : ∀ i : Fin n, c₀ i = gC i.1 := fun i ↦ by
    dsimp only [c₀]; rw [TauCeti.polyToCodeword_apply, hgC]
  have hc₀_supp : ∀ i : Fin n, c₀ i ≠ 0 ↔ decide (gC i.1 ≠ 0) = true := fun i ↦ by
    rw [hc₀_val, decide_eq_true_eq]
  have hc₀_ne : c₀ ≠ 0 := fun hz ↦ by
    have : (0 : ℕ) < n := by omega
    exact h0 ((hc₀_val ⟨0, this⟩).symm.trans (congrFun hz ⟨0, this⟩))
  have hc₀_wt : hammingNorm c₀ = (List.range n).countP (fun k ↦ decide (gC k ≠ 0)) := by
    rw [← card_filter_range_eq_countP, hammingNorm]
    refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2,
        (hc₀_supp i).mp (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ ↦ Fin.ext)
      (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hc₀_supp _).mpr (Finset.mem_filter.mp hk).2⟩, rfl⟩)
  have hc₀_sum : ∑ i : Fin n, c₀ i = g.eval 1 := by
    have hev := TauCeti.eval_codewordToPoly c₀ 1
    have hcp : TauCeti.codewordToPoly c₀ = g :=
      TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt (hg_deg ▸ hmn)
    simpa [hcp] using hev.symm
  exact ⟨hg_mon, hc₀_mem, hc₀_ne, hc₀_supp, hc₀_wt, hc₀_sum⟩

end Papers.arxiv_2511_15207
