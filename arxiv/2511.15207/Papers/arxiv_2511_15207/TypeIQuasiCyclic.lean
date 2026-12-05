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
public import Papers.arxiv_2511_15207.TypeICyclicBase

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quasi-Cyclic Type-I Regular GRCs

Block-wise cyclic shift permutation `quasiCyclicPerm`, coordinate-interleaving equivalence
with `TauCeti.IsQuasiCyclicCode`, $1$-generator Type-I quasi-cyclic codes, and Theorem 5
(`subBlockMinDist_regularTypeIGRC_quasiCyclic_bounds`) (`arXiv:2511.15207v1`, Section IV.B).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2511_15207

section QuasiCyclicTypeIGRC

/-- Block-wise cyclic shift permutation $\pi_\ell$ on `Fin (ℓ * n)`, applying
`TauCeti.cyclicShiftPerm n` independently within each of the `ℓ` length-`n` sub-blocks. -/
def quasiCyclicPerm (ℓ n : ℕ) : Equiv.Perm (Fin (ℓ * n)) :=
  finProdFinEquiv.symm.trans
    (((Equiv.refl (Fin ℓ)).prodCongr (TauCeti.cyclicShiftPerm n)).trans finProdFinEquiv)

/-- Definitional expansion of `quasiCyclicPerm`. -/
theorem quasiCyclicPerm_def (ℓ n : ℕ) :
    quasiCyclicPerm ℓ n =
      finProdFinEquiv.symm.trans
        (((Equiv.refl (Fin ℓ)).prodCongr (TauCeti.cyclicShiftPerm n)).trans finProdFinEquiv) := by
  rfl

/-- `quasiCyclicPerm` preserves the block index `j : Fin ℓ` and cyclically shifts `i : Fin n`. -/
@[simp, grind =] theorem quasiCyclicPerm_apply (ℓ n : ℕ) (j : Fin ℓ) (i : Fin n) :
    quasiCyclicPerm ℓ n (finProdFinEquiv (j, i)) =
      finProdFinEquiv (j, TauCeti.cyclicShiftPerm n i) := by
  simp [quasiCyclicPerm]

private lemma quasiCyclicPerm_pow_apply (ℓ n s : ℕ) (j : Fin ℓ) (i : Fin n) :
    (quasiCyclicPerm ℓ n ^ s) (finProdFinEquiv (j, i)) =
      finProdFinEquiv (j, (TauCeti.cyclicShiftPerm n ^ s) i) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, quasiCyclicPerm_apply,
      pow_succ', Equiv.Perm.mul_apply]

private lemma quasiCyclicPerm_pow_self (ℓ n : ℕ) [NeZero n] :
    quasiCyclicPerm ℓ n ^ n = 1 := by
  ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨j, i⟩
  rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
    quasiCyclicPerm_pow_apply, Equiv.Perm.one_apply]
  congr 1; apply congrArg (fun x ↦ finProdFinEquiv (j, x)); apply Fin.ext
  rw [cyclicShiftPerm_pow_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

/-- Coordinate interleaving bijection on `Fin (ℓ * n)` mapping interleaved coordinate `j + ℓ * i`
(`i : Fin n`, `j : Fin ℓ`) to block-contiguous coordinate `i + n * j`. -/
def quasiCyclicInterleaveEquiv (ℓ n : ℕ) : Fin (ℓ * n) ≃ Fin (ℓ * n) :=
  (finCongr (Nat.mul_comm ℓ n)).trans
    (finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin n) (Fin ℓ)).trans finProdFinEquiv))

/-- Definitional expansion of `quasiCyclicInterleaveEquiv`. -/
theorem quasiCyclicInterleaveEquiv_def (ℓ n : ℕ) :
    quasiCyclicInterleaveEquiv ℓ n =
      (finCongr (Nat.mul_comm ℓ n)).trans
        (finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin n) (Fin ℓ)).trans finProdFinEquiv)) := by
  rfl

private lemma interleave_conj_cyclicShiftPerm_pow {ℓ n : ℕ} [NeZero ℓ] [NeZero n]
    (k : Fin (ℓ * n)) :
    have : NeZero (ℓ * n) := ⟨Nat.mul_ne_zero (NeZero.ne ℓ) (NeZero.ne n)⟩
    quasiCyclicInterleaveEquiv ℓ n ((TauCeti.cyclicShiftPerm (ℓ * n) ^ ℓ) k) =
      quasiCyclicPerm ℓ n (quasiCyclicInterleaveEquiv ℓ n k) := by
  have hln : NeZero (ℓ * n) := ⟨Nat.mul_ne_zero (NeZero.ne ℓ) (NeZero.ne n)⟩
  rcases hki : finProdFinEquiv.symm (finCongr (Nat.mul_comm ℓ n) k) with ⟨i, j⟩
  have hk_eq : finCongr (Nat.mul_comm ℓ n) k = finProdFinEquiv (i, j) :=
    (finProdFinEquiv.apply_symm_apply _).symm.trans (congrArg finProdFinEquiv hki)
  have hk_val : (k : ℕ) = j.1 + ℓ * i.1 := by
    have hv := congrArg Fin.val hk_eq; simpa [finProdFinEquiv_apply_val] using hv
  have hsh_eq : finCongr (Nat.mul_comm ℓ n) ((TauCeti.cyclicShiftPerm (ℓ * n) ^ ℓ) k) =
      finProdFinEquiv (TauCeti.cyclicShiftPerm n i, j) := by
    apply Fin.ext
    change (((TauCeti.cyclicShiftPerm (ℓ * n) ^ ℓ) k) : ℕ) = _
    rw [cyclicShiftPerm_pow_val, hk_val, finProdFinEquiv_apply_val,
      TauCeti.cyclicShiftPerm_apply_val]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.2) with hlt | heq
    · have hbound : j.1 + ℓ * i.1 + ℓ < ℓ * n := by
        have hpos_l := NeZero.pos ℓ; have hpos_n := NeZero.pos n
        have hle1 : j.1 ≤ ℓ - 1 := Nat.le_sub_one_of_lt j.2
        have hle2 : i.1 + 1 ≤ n - 1 := Nat.le_sub_one_of_lt hlt
        nlinarith [Nat.sub_add_cancel hpos_l, Nat.sub_add_cancel hpos_n]
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hbound]
      change j.1 + ℓ * i.1 + ℓ = j.1 + ℓ * (i.1 + 1); ring
    · have hmul_eq : j.1 + ℓ * i.1 + ℓ = j.1 + ℓ * n := by
        calc j.1 + ℓ * i.1 + ℓ = j.1 + ℓ * (i.1 + 1) := by ring
          _ = j.1 + ℓ * n := by rw [← Nat.succ_eq_add_one, heq]
      have hj_lt : j.1 < ℓ * n := lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_right ℓ (NeZero.pos n))
      change (j.1 + ℓ * i.1 + ℓ) % (ℓ * n) = j.1 + ℓ * ((i.1 + 1) % n)
      rw [← Nat.succ_eq_add_one, heq, Nat.mod_self, Nat.mul_zero, Nat.add_zero, hmul_eq,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
  simp [quasiCyclicInterleaveEquiv, hk_eq, hsh_eq]

/-- Reindexing a block-wise code on `Fin (ℓ * n)` along `quasiCyclicInterleaveEquiv ℓ n` yields a
`TauCeti.IsQuasiCyclicCode` of index `ℓ` if and only if the code is closed under
`permAct (quasiCyclicPerm ℓ n)`. -/
theorem isQuasiCyclicCode_reindex_iff {F : Type*} [Field F] {ℓ n : ℕ} [NeZero ℓ] [NeZero n]
    (C₀ : TauCeti.LinearCode F (Fin (ℓ * n))) :
    TauCeti.IsQuasiCyclicCode ℓ (TauCeti.reindex C₀ (quasiCyclicInterleaveEquiv ℓ n)) ↔
      ∀ c ∈ C₀, permAct (quasiCyclicPerm ℓ n) c ∈ C₀ := by
  have hln : NeZero (ℓ * n) := ⟨Nat.mul_ne_zero (NeZero.ne ℓ) (NeZero.ne n)⟩
  let e := quasiCyclicInterleaveEquiv ℓ n
  let σ := quasiCyclicPerm ℓ n
  let τ := TauCeti.cyclicShiftPerm (ℓ * n) ^ ℓ
  have hconj_symm : ∀ k : Fin (ℓ * n), e (τ.symm k) = σ.symm (e k) := fun k ↦ by
    apply σ.injective; rw [σ.apply_symm_apply, ← interleave_conj_cyclicShiftPerm_pow (τ.symm k),
      τ.apply_symm_apply]
  have hshift_eq : ∀ y : Fin (ℓ * n) → F, ∀ k : Fin (ℓ * n),
      (((TauCeti.cyclicShiftEquiv F (ℓ * n)) ^ ℓ) y) k = y (τ.symm k) := fun y k ↦ by
    rw [← TauCeti.constacyclicShiftEquiv_one F (ℓ * n),
      TauCeti.constacyclicShiftEquiv_pow_apply (1 : Fˣ) ℓ y k]
    simp [τ]
  have hpow_mem : ∀ {π : Equiv.Perm (Fin (ℓ * n))}, (∀ c ∈ C₀, permAct π c ∈ C₀) →
      ∀ (s : ℕ) {c : Fin (ℓ * n) → F}, c ∈ C₀ → permAct (π ^ s) c ∈ C₀ := by
    intro π hπ s; induction s with
    | zero => intro c hc; exact hc
    | succ s ih =>
      intro c hc
      have hmul : permAct (π ^ (s + 1)) c = permAct π (permAct (π ^ s) c) := by rw [pow_succ]; rfl
      rw [hmul]; exact hπ _ (ih hc)
  have hsymm_eq : σ.symm = σ ^ (n - 1) := by
    ext idx; apply congrArg Fin.val; apply σ.injective
    rw [σ.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
      Nat.sub_add_cancel NeZero.one_le, quasiCyclicPerm_pow_self, Equiv.Perm.one_apply]
  have hσ_eq : σ = σ.symm ^ (n - 1) := by
    ext idx; apply congrArg Fin.val; apply σ.symm.injective
    have hpow_inv : σ.symm ^ n = 1 := by
      have h1 : σ.symm = σ⁻¹ := rfl
      rw [h1, inv_pow, quasiCyclicPerm_pow_self, inv_one]
    rw [σ.symm_apply_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
      Nat.sub_add_cancel NeZero.one_le, hpow_inv, Equiv.Perm.one_apply]
  have hmem_symm_of_qc : ∀ {c : Fin (ℓ * n) → F}, c ∈ C₀ →
      (∀ z ∈ TauCeti.reindex C₀ e, ((TauCeti.cyclicShiftEquiv F (ℓ * n)) ^ ℓ) z ∈
        TauCeti.reindex C₀ e) → permAct σ.symm c ∈ C₀ := fun {c} hc hqc ↦ by
    have hmem := hqc (fun k ↦ c (e k)) (TauCeti.mem_reindex.mpr ⟨c, hc, fun _ ↦ rfl⟩)
    obtain ⟨w, hw, hwe⟩ := TauCeti.mem_reindex.mp hmem
    have hweq : w = permAct σ.symm c := funext fun idx ↦ by
      have hk := hwe (e.symm idx)
      have he1 : e (e.symm idx) = idx := e.apply_symm_apply idx
      rw [he1, hshift_eq, hconj_symm] at hk
      change w idx = c (σ.symm (e (e.symm idx))) at hk; rwa [he1] at hk
    exact hweq ▸ hw
  rw [TauCeti.isQuasiCyclicCode_iff]
  refine ⟨fun hqc c hc ↦ ?_, fun hclosed y hy ↦ ?_⟩
  · have hclosed_symm : ∀ w ∈ C₀, permAct σ.symm w ∈ C₀ := fun w hw ↦ hmem_symm_of_qc hw hqc
    change permAct σ c ∈ C₀; rw [hσ_eq]; exact hpow_mem hclosed_symm (n - 1) hc
  · obtain ⟨c, hc, hce⟩ := TauCeti.mem_reindex.mp hy
    have hy_eq : y = fun k ↦ c (e k) := funext fun k ↦ (hce k).symm
    have hsymm_mem : permAct σ.symm c ∈ C₀ := hsymm_eq ▸ hpow_mem hclosed (n - 1) hc
    refine TauCeti.mem_reindex.mpr ⟨permAct σ.symm c, hsymm_mem, fun k ↦ ?_⟩
    rw [hshift_eq, hy_eq]; change c (σ.symm (e k)) = c (e (τ.symm k)); rw [hconj_symm]

/-- Generator map of a 1-generator quasi-cyclic code of index `ℓ` and co-index `n` with base
generator `g` and block multipliers `f : Fin ℓ → F[X]`, sending `a : F[X]` to the block-wise
polynomial evaluations `(a * (g * f j)) %ₘ (X ^ n - 1)` for `j : Fin ℓ`. -/
noncomputable def oneGenTypeIQuasiCyclicMap {F : Type*} [Field F] (ℓ n : ℕ) (g : F[X])
    (f : Fin ℓ → F[X]) : F[X] →ₗ[F] (Fin (ℓ * n) → F) where
  toFun a idx :=
    let p := finProdFinEquiv.symm idx
    TauCeti.polyToCodeword n ((a * (g * f p.1)) %ₘ (X ^ n - 1)) p.2
  map_add' _ _ := by ext idx; simp only [Pi.add_apply, add_mul, add_modByMonic, map_add]
  map_smul' c a := by
    ext idx
    have hsm : (c • a) * (g * f (finProdFinEquiv.symm idx).1) =
        c • (a * (g * f (finProdFinEquiv.symm idx).1)) := by
      simp [Algebra.smul_def, mul_assoc]
    simp only [RingHom.id_apply, Pi.smul_apply, hsm, smul_modByMonic, map_smul]

/-- Definitional expansion of `oneGenTypeIQuasiCyclicMap`. -/
theorem oneGenTypeIQuasiCyclicMap_def {F : Type*} [Field F] (ℓ n : ℕ) (g : F[X])
    (f : Fin ℓ → F[X]) (a : F[X]) (idx : Fin (ℓ * n)) :
    oneGenTypeIQuasiCyclicMap ℓ n g f a idx =
      let p := finProdFinEquiv.symm idx
      TauCeti.polyToCodeword n ((a * (g * f p.1)) %ₘ (X ^ n - 1)) p.2 := by rfl

/-- Evaluation of `oneGenTypeIQuasiCyclicMap ℓ n g f a` on block `j : Fin ℓ` and coordinate
`i : Fin n`. -/
@[simp, grind =] theorem oneGenTypeIQuasiCyclicMap_apply {F : Type*} [Field F] (ℓ n : ℕ)
    (g : F[X]) (f : Fin ℓ → F[X]) (a : F[X]) (j : Fin ℓ) (i : Fin n) :
    oneGenTypeIQuasiCyclicMap ℓ n g f a (finProdFinEquiv (j, i)) =
      TauCeti.polyToCodeword n ((a * (g * f j)) %ₘ (X ^ n - 1)) i := by
  dsimp only [oneGenTypeIQuasiCyclicMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Equiv.symm_apply_apply]

/-- 1-generator quasi-cyclic code of index `ℓ` and co-index `n` with generator tuple
`(g, g * f 1, ..., g * f (ℓ - 1))` (with `f 0 = 1`). -/
noncomputable def oneGenTypeIQuasiCyclicCode {F : Type*} [Field F] (ℓ n : ℕ) (g : F[X])
    (f : Fin ℓ → F[X]) : TauCeti.LinearCode F (Fin (ℓ * n)) :=
  LinearMap.range (oneGenTypeIQuasiCyclicMap ℓ n g f)

/-- Definitional expansion of `oneGenTypeIQuasiCyclicCode`. -/
theorem oneGenTypeIQuasiCyclicCode_def {F : Type*} [Field F] (ℓ n : ℕ) (g : F[X])
    (f : Fin ℓ → F[X]) :
    oneGenTypeIQuasiCyclicCode ℓ n g f = LinearMap.range (oneGenTypeIQuasiCyclicMap ℓ n g f) := by
  rfl

/-- Membership characterization for `oneGenTypeIQuasiCyclicCode`. -/
@[simp, grind =] theorem mem_oneGenTypeIQuasiCyclicCode {F : Type*} [Field F] {ℓ n : ℕ}
    {g : F[X]} {f : Fin ℓ → F[X]} {c : Fin (ℓ * n) → F} :
    c ∈ oneGenTypeIQuasiCyclicCode ℓ n g f ↔
      ∃ a : F[X], oneGenTypeIQuasiCyclicMap ℓ n g f a = c := Iff.rfl

private lemma polyToCodeword_modByMonic_X_pow_sub_one {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (p : F[X]) :
    TauCeti.codewordToPoly (TauCeti.polyToCodeword n (p %ₘ (X ^ n - 1))) = p %ₘ (X ^ n - 1) := by
  have hmon : (X ^ n - 1 : F[X]).Monic := by rw [← C_1]; exact monic_X_pow_sub_C 1 (NeZero.ne n)
  exact TauCeti.codewordToPoly_polyToCodeword_of_degree_lt
    ((degree_modByMonic_lt p hmon).trans_le (by rw [← C_1, degree_X_pow_sub_C (NeZero.pos n)]))

private lemma polyToCodeword_mod_eq_zero_iff_dvd {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (p : F[X]) :
    TauCeti.polyToCodeword n (p %ₘ (X ^ n - 1)) = 0 ↔ (X ^ n - 1 : F[X]) ∣ p := by
  have hmon : (X ^ n - 1 : F[X]).Monic := by rw [← C_1]; exact monic_X_pow_sub_C 1 (NeZero.ne n)
  rw [← modByMonic_eq_zero_iff_dvd hmon]
  exact ⟨fun h ↦ by
    have := congrArg TauCeti.codewordToPoly h
    rwa [polyToCodeword_modByMonic_X_pow_sub_one, map_zero] at this, fun h ↦ by simp [h]⟩

private lemma polyToCodeword_mod_mem_cyclicCode {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g h : F[X]} (hgh : g * h = X ^ n - 1) (p : F[X]) :
    TauCeti.polyToCodeword n ((p * g) %ₘ (X ^ n - 1)) ∈ TauCeti.cyclicCodeOfGenPoly n g := by
  have hmon : (X ^ n - 1 : F[X]).Monic := by rw [← C_1]; exact monic_X_pow_sub_C 1 (NeZero.ne n)
  have hdeg : ((p * g) %ₘ (X ^ n - 1)).degree < ((n : ℕ) : WithBot ℕ) :=
    (degree_modByMonic_lt _ hmon).trans_le (by rw [← C_1, degree_X_pow_sub_C (NeZero.pos n)])
  have hrem_eq : (p * g) %ₘ (X ^ n - 1) = p * g - (X ^ n - 1) * ((p * g) /ₘ (X ^ n - 1)) := by
    have := modByMonic_add_div (p * g) (X ^ n - 1); linear_combination this
  have hdvd : g ∣ (p * g) %ₘ (X ^ n - 1) := by
    rw [hrem_eq]; exact dvd_sub (dvd_mul_left g p) (dvd_trans ⟨h, hgh.symm⟩ (dvd_mul_right _ _))
  exact TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg hdvd

private lemma cyclicShiftAct_polyToCodeword_mod {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (p : F[X]) :
    permAct (TauCeti.cyclicShiftPerm n) (TauCeti.polyToCodeword n (p %ₘ (X ^ n - 1))) =
      TauCeti.polyToCodeword n ((X ^ (n - 1) * p) %ₘ (X ^ n - 1)) := by
  let v := TauCeti.polyToCodeword n (p %ₘ (X ^ n - 1))
  let w := TauCeti.polyToCodeword n ((X ^ (n - 1) * p) %ₘ (X ^ n - 1))
  apply (TauCeti.cyclicShiftEquiv F n).injective
  have hleft : TauCeti.cyclicShiftEquiv F n (permAct (TauCeti.cyclicShiftPerm n) v) = v := by
    have heq : permAct (TauCeti.cyclicShiftPerm n) v = cyclicShiftAct v := by
      ext i; rw [permAct_apply, cyclicShiftAct_apply]
    have h1 : TauCeti.cyclicShiftEquiv F n (cyclicShiftAct v) =
        TauCeti.cyclicShift F n (cyclicShiftAct v) := by rw [TauCeti.cyclicShift_def]; rfl
    rw [heq, h1]; exact cyclicShift_cyclicShiftAct v
  have hright_eq : TauCeti.cyclicShiftEquiv F n w = TauCeti.cyclicShift F n w := by
    rw [TauCeti.cyclicShift_def]; rfl
  rw [hleft, hright_eq]
  apply TauCeti.codewordToPoly_injective
  have hw_poly := polyToCodeword_modByMonic_X_pow_sub_one (n := n) (X ^ (n - 1) * p)
  have hv_poly := polyToCodeword_modByMonic_X_pow_sub_one (n := n) p
  have hdiv : (X ^ n - 1 : F[X]) ∣
      X * ((X ^ (n - 1) * p) %ₘ (X ^ n - 1)) - C (w ⟨n - 1, Nat.sub_lt (NeZero.pos n)
        Nat.one_pos⟩) * (X ^ n - 1) - p %ₘ (X ^ n - 1) := by
    have hd1 : (X ^ n - 1 : F[X]) ∣ (X ^ (n - 1) * p) %ₘ (X ^ n - 1) - X ^ (n - 1) * p :=
      ⟨-((X ^ (n - 1) * p) /ₘ (X ^ n - 1)), by
        have := modByMonic_add_div (X ^ (n - 1) * p) (X ^ n - 1); linear_combination this⟩
    have hd2 : (X ^ n - 1 : F[X]) ∣ p %ₘ (X ^ n - 1) - p :=
      ⟨-(p /ₘ (X ^ n - 1)), by have := modByMonic_add_div p (X ^ n - 1); linear_combination this⟩
    have hx : X * (X ^ (n - 1) * p) = X ^ n * p := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel NeZero.one_le]
    have hid : X * ((X ^ (n - 1) * p) %ₘ (X ^ n - 1)) -
        C (w ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) * (X ^ n - 1) - p %ₘ (X ^ n - 1) =
        X * ((X ^ (n - 1) * p) %ₘ (X ^ n - 1) - X ^ (n - 1) * p) + (X ^ n - 1) * p -
          (p %ₘ (X ^ n - 1) - p) - C (w ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) *
            (X ^ n - 1) := by
      linear_combination hx
    rw [hid]
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hd1 X) (dvd_mul_right _ p)) hd2)
      (dvd_mul_left _ _)
  have hdeg_lt : (X * ((X ^ (n - 1) * p) %ₘ (X ^ n - 1)) -
      C (w ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) * (X ^ n - 1) -
      p %ₘ (X ^ n - 1)).degree < (X ^ n - 1 : F[X]).degree := by
    have hn1 : (X ^ n - 1 : F[X]).degree = n := by
      rw [← C_1, degree_X_pow_sub_C (NeZero.pos n)]
    have hcw : TauCeti.codewordToPoly (TauCeti.cyclicShift F n w) =
        X * ((X ^ (n - 1) * p) %ₘ (X ^ n - 1)) -
          C (w ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) * (X ^ n - 1) := by
      rw [TauCeti.codewordToPoly_cyclicShift, hw_poly]
    rw [← hcw, ← hv_poly, hn1]
    have hdeg_lt_n : ∀ z : Fin n → F, (TauCeti.codewordToPoly z).degree < n := fun z ↦ by
      by_cases hz : TauCeti.codewordToPoly z = 0
      · simp [hz]
      · exact lt_of_le_of_lt degree_le_natDegree
          (WithBot.coe_lt_coe.mpr (TauCeti.natDegree_codewordToPoly_lt _))
    exact (degree_sub_le _ _).trans_lt (max_lt (hdeg_lt_n _) (hdeg_lt_n _))
  have hzero := eq_zero_of_dvd_of_degree_lt hdiv hdeg_lt
  rw [hv_poly, TauCeti.codewordToPoly_cyclicShift, hw_poly]
  exact (sub_eq_zero.mp hzero).symm

private lemma permAct_quasiCyclicPerm_oneGenMap {F : Type*} [Field F] {ℓ n : ℕ} [NeZero n]
    (g : F[X]) (f : Fin ℓ → F[X]) (a : F[X]) :
    permAct (quasiCyclicPerm ℓ n) (oneGenTypeIQuasiCyclicMap ℓ n g f a) =
      oneGenTypeIQuasiCyclicMap ℓ n g f (X ^ (n - 1) * a) := by
  ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨j, i⟩
  rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
    permAct_apply, quasiCyclicPerm_apply, oneGenTypeIQuasiCyclicMap_apply,
    oneGenTypeIQuasiCyclicMap_apply, mul_assoc]
  exact congrFun (cyclicShiftAct_polyToCodeword_mod (a * (g * f j))) i

/-- `oneGenTypeIQuasiCyclicCode ℓ n g f` reindexed along `quasiCyclicInterleaveEquiv ℓ n` is a
`TauCeti.IsQuasiCyclicCode` of index `ℓ`. -/
theorem isQuasiCyclicCode_reindex_oneGenTypeIQuasiCyclicCode {F : Type*} [Field F] {ℓ n : ℕ}
    [NeZero ℓ] [NeZero n] (g : F[X]) (f : Fin ℓ → F[X]) :
    TauCeti.IsQuasiCyclicCode ℓ
      (TauCeti.reindex (oneGenTypeIQuasiCyclicCode ℓ n g f)
        (quasiCyclicInterleaveEquiv ℓ n)) := by
  rw [isQuasiCyclicCode_reindex_iff]
  rintro c ⟨a, rfl⟩
  exact ⟨X ^ (n - 1) * a, (permAct_quasiCyclicPerm_oneGenMap g f a).symm⟩

private lemma oneGenTypeIQuasiCyclicMap_eq_zero_iff {F : Type*} [Field F] {ℓ n : ℕ} [NeZero n]
    {g h : F[X]} (hgh : g * h = X ^ n - 1) {f : Fin ℓ → F[X]}
    (hcop : ∀ p : F[X], Irreducible p → p ∣ h → ∃ j : Fin ℓ, ¬ (p ∣ f j)) (a : F[X]) :
    oneGenTypeIQuasiCyclicMap ℓ n g f a = 0 ↔ h ∣ a := by
  classical
  have hg0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨h, hgh.symm⟩
  have hh0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨g, ((mul_comm h g).trans hgh).symm⟩
  constructor
  · intro h0
    have hall : ∀ j : Fin ℓ, h ∣ a * f j := fun j ↦ by
      have hj0 : TauCeti.polyToCodeword n ((a * (g * f j)) %ₘ (X ^ n - 1)) = 0 := funext fun i ↦
        by simpa using congrFun h0 (finProdFinEquiv (j, i))
      have hdvd := (polyToCodeword_mod_eq_zero_iff_dvd _).mp hj0
      rw [← hgh, show a * (g * f j) = g * (a * f j) by ring] at hdvd
      exact (mul_dvd_mul_iff_left hg0).mp hdvd
    let d := EuclideanDomain.gcd a h
    have hd_dvd_a : d ∣ a := EuclideanDomain.gcd_dvd_left a h
    have hd_dvd_h : d ∣ h := EuclideanDomain.gcd_dvd_right a h
    obtain ⟨u, hu⟩ := hd_dvd_h
    have hu_dvd : u ∣ h := ⟨d, hu.trans (mul_comm d u)⟩
    by_contra hna
    have hu_pos : 0 < u.natDegree := by
      by_contra hle
      obtain ⟨v, hv⟩ := isUnit_of_natDegree_eq_zero (right_ne_zero_of_mul (hu ▸ hh0)) (by omega)
      have hh_dvd_d : h ∣ d := ⟨(v⁻¹ : F[X]ˣ), by rw [hu, mul_assoc, ← hv, Units.mul_inv, mul_one]⟩
      exact hna (dvd_trans hh_dvd_d hd_dvd_a)
    obtain ⟨p, hp_irr, hpu⟩ := exists_irreducible_of_natDegree_pos hu_pos
    obtain ⟨j, hj⟩ := hcop p hp_irr (dvd_trans hpu hu_dvd)
    have hda : d = a * EuclideanDomain.gcdA a h + h * EuclideanDomain.gcdB a h :=
      EuclideanDomain.gcd_eq_gcd_ab a h
    have hd_dvd_fj : h ∣ d * f j := by
      rw [hda, add_mul, mul_assoc a _ (f j), mul_comm _ (f j), ← mul_assoc a]
      exact dvd_add (dvd_mul_of_dvd_left (hall j) _) (dvd_mul_of_dvd_left (dvd_mul_right h _) _)
    have hp_dvd_fj : p ∣ f j := by
      have hdvd' : d * p ∣ d * f j := dvd_trans (hu ▸ mul_dvd_mul_left d hpu) hd_dvd_fj
      exact (mul_dvd_mul_iff_left (left_ne_zero_of_mul (hu ▸ hh0))).mp hdvd'
    exact hj hp_dvd_fj
  · rintro ⟨q, rfl⟩
    ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨j, i⟩
    rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
      oneGenTypeIQuasiCyclicMap_apply, Pi.zero_apply]
    have hdvd : X ^ n - 1 ∣ h * q * (g * f j) := ⟨q * f j, by rw [← hgh]; ring⟩
    rw [(polyToCodeword_mod_eq_zero_iff_dvd _).mpr hdvd, Pi.zero_apply]

/-- Dimension of `oneGenTypeIQuasiCyclicCode ℓ n g f` equals `h.natDegree` when `g * h = X ^ n - 1`
and no irreducible factor of `h` divides all multipliers `f j`. -/
theorem finrank_oneGenTypeIQuasiCyclicCode {F : Type*} [Field F] {ℓ n : ℕ}
    [NeZero n] {g h : F[X]} (hgh : g * h = X ^ n - 1) {f : Fin ℓ → F[X]}
    (hcop : ∀ p : F[X], Irreducible p → p ∣ h → ∃ j : Fin ℓ, ¬ (p ∣ f j)) :
    Module.finrank F (oneGenTypeIQuasiCyclicCode ℓ n g f) = h.natDegree := by
  classical
  have hh0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨g, ((mul_comm h g).trans hgh).symm⟩
  let hMon : F[X] := h * C h.leadingCoeff⁻¹
  have hhMon_mon : hMon.Monic := monic_mul_leadingCoeff_inv hh0
  have hhMon_deg : hMon.natDegree = h.natDegree := by
    have hc : (C h.leadingCoeff⁻¹).natDegree = 0 := natDegree_C _
    have hlc0 : C h.leadingCoeff⁻¹ ≠ 0 := C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hh0))
    rw [natDegree_mul hh0 hlc0, hc, add_zero]
  have hh_assoc : ∀ p : F[X], hMon ∣ p ↔ h ∣ p := fun p ↦ by
    have hdiv : hMon ∣ h := ⟨C h.leadingCoeff, by
      dsimp only [hMon]; rw [mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hh0),
        C_1, mul_one]⟩
    exact ⟨fun hp ↦ dvd_trans ⟨C h.leadingCoeff⁻¹, rfl⟩ hp, fun hp ↦ dvd_trans hdiv hp⟩
  let φ : (Fin h.natDegree → F) →ₗ[F] (Fin (ℓ * n) → F) :=
    (oneGenTypeIQuasiCyclicMap ℓ n g f).comp TauCeti.codewordToPoly
  have hinj : Function.Injective φ :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun u hu ↦ by
      have h0 : oneGenTypeIQuasiCyclicMap ℓ n g f (TauCeti.codewordToPoly u) = 0 := hu
      rw [oneGenTypeIQuasiCyclicMap_eq_zero_iff hgh hcop] at h0
      by_contra hu0
      have hcp0 : TauCeti.codewordToPoly u ≠ 0 :=
        fun hcz ↦ hu0 (TauCeti.codewordToPoly_injective (hcz.trans (map_zero _).symm))
      have hdeg_le := natDegree_le_of_dvd h0 hcp0
      have hdeg_lt : (TauCeti.codewordToPoly u).degree < (h.natDegree : WithBot ℕ) :=
        TauCeti.degree_codewordToPoly_lt u
      rw [degree_eq_natDegree hcp0, Nat.cast_lt] at hdeg_lt; omega)
  have hrange : LinearMap.range φ = oneGenTypeIQuasiCyclicCode ℓ n g f := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩; exact ⟨TauCeti.codewordToPoly u, rfl⟩
    · rintro _ ⟨a, rfl⟩
      by_cases h0 : h.natDegree = 0
      · have hunit := isUnit_of_natDegree_eq_zero hh0 h0
        refine ⟨0, ?_⟩
        rw [map_zero, Eq.comm, oneGenTypeIQuasiCyclicMap_eq_zero_iff hgh hcop]
        exact hunit.dvd
      · have : NeZero h.natDegree := ⟨h0⟩
        have hdeg_rem : (a %ₘ hMon).degree < ((h.natDegree : ℕ) : WithBot ℕ) :=
          (degree_modByMonic_lt a hhMon_mon).trans_le
            (by rw [degree_eq_natDegree hhMon_mon.ne_zero, hhMon_deg])
        refine ⟨TauCeti.polyToCodeword h.natDegree (a %ₘ hMon), ?_⟩
        dsimp only [φ, LinearMap.comp_apply]
        rw [TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hdeg_rem, ← sub_eq_zero, ← map_sub,
          oneGenTypeIQuasiCyclicMap_eq_zero_iff hgh hcop, ← hh_assoc]
        exact ⟨-(a /ₘ hMon), by have := modByMonic_add_div a hMon; linear_combination this⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Number of block multipliers `f j` (`j : Fin ℓ`) not coprime to the parity-check polynomial `h`.
When `f 0 = 1`, `IsCoprime (f 0) h` holds so `deltaCount h f` counts indices `j ≠ 0` with
`gcd(f j, h) ≠ 1`. -/
noncomputable def deltaCount {F : Type*} [Field F] {ℓ : ℕ} (h : F[X])
    (f : Fin ℓ → F[X]) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun j : Fin ℓ ↦ ¬ IsCoprime (f j) h).card

/-- Definitional expansion of `deltaCount`. -/
theorem deltaCount_def {F : Type*} [Field F] {ℓ : ℕ} (h : F[X]) (f : Fin ℓ → F[X]) :
    deltaCount h f =
      let _ := Classical.propDecidable
      (Finset.univ.filter fun j : Fin ℓ ↦ ¬ IsCoprime (f j) h).card := by rfl

/-- Sub-block minimum distance lower and upper bounds for a Type-I
regular GRC constructed from a 1-generator quasi-cyclic code
`C₀ = oneGenTypeIQuasiCyclicCode ℓ n g f` with `g * h = X ^ n - 1`, `f 0 = 1`,
`AtMostOneLinearFactor h`, `HasIrredFactorDegGeTwo h`, and `1 ≤ r ≤ m ≤ kappaDeg h`. -/
theorem subBlockMinDist_regularTypeIGRC_quasiCyclic_bounds
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ℓ n : ℕ} [NeZero ℓ] [NeZero n]
    {g h : F[X]} (hgh : g * h = X ^ n - 1) {f : Fin ℓ → F[X]} (hf0 : f 0 = 1)
    (hlin : AtMostOneLinearFactor h) (hirr : HasIrredFactorDegGeTwo h)
    {m r : ℕ} (hm : m ≤ kappaDeg h) (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    let C₀ := oneGenTypeIQuasiCyclicCode ℓ n g f
    let G := regularTypeIGRC C₀ (quasiCyclicPerm ℓ n) m
    let d := (C₀ : Set (Fin (ℓ * n) → F)).hammingMinDist
    let k := Module.finrank F C₀
    let δ := deltaCount h f
    min (TauCeti.griesmerBound (Fintype.card F) r d) ((ℓ - δ) * n) ≤ subBlockMinDist G r ∧
      (δ = 0 → TauCeti.griesmerBound (Fintype.card F) r d ≤ subBlockMinDist G r) ∧
      subBlockMinDist G r ≤ ℓ * n - k + r ∧
      (0 < δ → subBlockMinDist G r ≤ min (ℓ * n - k + r) ((ℓ - 1) * n)) := by
  classical
  intro C₀ G d k δ
  have hcop : ∀ p : F[X], Irreducible p → p ∣ h → ∃ j : Fin ℓ, ¬ (p ∣ f j) :=
    fun p hp _ ↦ ⟨0, fun hd ↦ hp.not_isUnit (isUnit_of_dvd_one (hf0 ▸ hd))⟩
  obtain ⟨_, hsum_deg, hh0⟩ := finrank_cyclicCode_mul hgh
  have hfin_C₀ : k = h.natDegree := finrank_oneGenTypeIQuasiCyclicCode hgh hcop
  obtain ⟨p₀, _, hph₀, _, _⟩ := exists_irred_dvd_natDegree_eq_kappaDeg hirr
  have hk_pos : 0 < k := by
    have := natDegree_le_of_dvd hph₀ hh0; rw [hfin_C₀]; omega
  have hC₀_ne : C₀ ≠ ⊥ := fun hbot ↦ by
    have : k = 0 := Submodule.finrank_eq_zero.mpr hbot; omega
  have hsing : subBlockMinDist G r ≤ ℓ * n - k + r := by
    let emb : Fin n → Fin (ℓ * n) := fun i ↦ finProdFinEquiv (0, i)
    have hemb : Function.Injective emb := fun a b h ↦
      (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2
    have hkn : k ≤ n := by rw [hfin_C₀]; omega
    exact subBlockMinDist_le_singleton_of_emb (quasiCyclicPerm ℓ n) emb hemb
      (fun i ↦ quasiCyclicPerm_apply ℓ n 0 i) hkn hr1 hrm
  have hqc_closed : ∀ w ∈ C₀, permAct (quasiCyclicPerm ℓ n) w ∈ C₀ := by
    rintro _ ⟨a, rfl⟩; exact ⟨X ^ (n - 1) * a, (permAct_quasiCyclicPerm_oneGenMap g f a).symm⟩
  have hqc_pow_mem : ∀ (s : ℕ) {w : Fin (ℓ * n) → F}, w ∈ C₀ →
      permAct (quasiCyclicPerm ℓ n ^ s) w ∈ C₀ := fun s ↦ by
    induction s with
    | zero => intro w hw; exact hw
    | succ s ih =>
      intro w hw
      rw [show permAct (quasiCyclicPerm ℓ n ^ (s + 1)) w =
        permAct (quasiCyclicPerm ℓ n) (permAct (quasiCyclicPerm ℓ n ^ s) w) by rw [pow_succ]; rfl]
      exact hqc_closed _ (ih hw)
  have hδ_eq : δ = (Finset.univ.filter fun j : Fin ℓ ↦ ¬ IsCoprime (f j) h).card := by
    dsimp only [δ]; rw [deltaCount_def]; exact congrArg Finset.card (Finset.ext fun j ↦ by simp)
  have hlow : min (TauCeti.griesmerBound (Fintype.card F) r d) ((ℓ - δ) * n) ≤
      subBlockMinDist G r := by
    rw [le_subBlockMinDist_iff hrm]; intro T hT
    have hT_pos : 0 < T.card := by omega
    rw [le_blockMinDist_iff_blockWeight
      (subBlockCodeFinset_ne_bot hC₀_ne (quasiCyclicPerm ℓ n) hT_pos)]
    intro y hy hy0
    rw [mem_subBlockCodeFinset] at hy; obtain ⟨w, hw, hwy⟩ := hy
    rw [mem_regularTypeIGRC] at hw; obtain ⟨c, hc, hwc⟩ := hw
    obtain ⟨a, ha_eq⟩ := hc
    have hc_mem : c ∈ C₀ := ⟨a, ha_eq⟩
    have hy_eq : ∀ (s : Fin T.card) (idx : Fin (ℓ * n)),
        y (finProdFinEquiv (s, idx)) = permAct (quasiCyclicPerm ℓ n ^ (T.orderEmbOfFin rfl s).1)
          c idx := fun s idx ↦ (hwy s idx).symm.trans (congrFun (hwc _) idx)
    have hc0 : c ≠ 0 := fun hcz ↦ hy0 (by
      ext pos; rcases hp : finProdFinEquiv.symm pos with ⟨s, idx⟩
      rw [(finProdFinEquiv.apply_symm_apply pos).symm.trans (congrArg finProdFinEquiv hp),
        hy_eq, hcz]; rfl)
    let blk : Fin ℓ → Fin n → F := fun j i ↦ c (finProdFinEquiv (j, i))
    have hblk_eq : ∀ j i, blk j i = TauCeti.polyToCodeword n ((a * (g * f j)) %ₘ (X ^ n - 1)) i :=
      fun j i ↦ by dsimp only [blk]; rw [← ha_eq, oneGenTypeIQuasiCyclicMap_apply]
    have hblk_mem : ∀ j, blk j ∈ TauCeti.cyclicCodeOfGenPoly n g := fun j ↦ by
      rw [show blk j = TauCeti.polyToCodeword n ((a * f j * g) %ₘ (X ^ n - 1)) from
        funext fun i ↦ by rw [hblk_eq, show a * (g * f j) = a * f j * g by ring]]
      exact polyToCodeword_mod_mem_cyclicCode hgh (a * f j)
    have hna_dvd : ¬ (h ∣ a) := fun hd ↦ hc0 (ha_eq ▸
      (oneGenTypeIQuasiCyclicMap_eq_zero_iff hgh hcop a).mpr hd)
    have hblk_nz_of_cop : ∀ j : Fin ℓ, IsCoprime (f j) h → blk j ≠ 0 := fun j hj h0 ↦ by
      have hdiv_all : X ^ n - 1 ∣ a * (g * f j) := (polyToCodeword_mod_eq_zero_iff_dvd _).mp
        (funext fun i ↦ by simpa [hblk_eq] using congrFun h0 i)
      rw [← hgh, show a * (g * f j) = g * (a * f j) by ring] at hdiv_all
      have hg0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨h, hgh.symm⟩
      exact hna_dvd (hj.symm.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left hg0).mp hdiv_all))
    by_cases hex : ∃ j₀ : Fin ℓ, blk j₀ ≠ 0 ∧ hammingNorm (blk j₀) < n
    · obtain ⟨j₀, hj₀_ne, hj₀_lt⟩ := hex
      have hli_j₀ := (linearIndependent_cyclicShifts_of_mem_cyclicCode hgh hlin hirr
        (hblk_mem j₀) hj₀_ne hj₀_lt hm).comp (T.orderEmbOfFin rfl)
        (T.orderEmbOfFin rfl).injective
      let rows : Fin T.card → Fin (ℓ * n) → F := fun s ↦
        permAct (quasiCyclicPerm ℓ n ^ (T.orderEmbOfFin rfl s).1) c
      have hli_rows : LinearIndependent F rows := by
        rw [Fintype.linearIndependent_iff]; intro coef hsum
        have hproj : ∑ s : Fin T.card, coef s •
            ((cyclicShiftAct^[(T.orderEmbOfFin rfl s).1]) (blk j₀)) = 0 := by
          ext i
          have hi := congrFun hsum (finProdFinEquiv (j₀, i))
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          refine Eq.trans ?_ hi; refine Finset.sum_congr rfl fun s _ ↦ congrArg (coef s * ·) ?_
          rw [← permAct_cyclicShiftPerm_pow_eq_iterate, permAct_apply]
          dsimp only [rows, blk]; rw [permAct_apply, quasiCyclicPerm_pow_apply]
        exact (Fintype.linearIndependent_iff.mp hli_j₀) coef hproj
      have hgb := griesmerBound_le_card_supportUnion_finset C₀ rows
        (fun s ↦ hqc_pow_mem _ hc_mem) hli_rows
      rw [← hT]
      refine le_trans (min_le_left _ _) (hgb.trans_eq ?_)
      rw [blockWeight_def]; congr 1; ext idx; simp [rows, hy_eq]
    · push Not at hex
      have hfull : ∀ j : Fin ℓ, IsCoprime (f j) h → ∀ i : Fin n, blk j i ≠ 0 := fun j hj ↦ by
        have hne := hblk_nz_of_cop j hj
        have hge := hex j hne
        have hle : hammingNorm (blk j) ≤ n :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
        have hcard : (Finset.univ.filter fun i : Fin n ↦ blk j i ≠ 0).card =
            (Finset.univ : Finset (Fin n)).card := by simpa [hammingNorm] using le_antisymm hle hge
        exact fun i ↦ (Finset.card_filter_eq_iff.mp hcard) i (Finset.mem_univ i)
      let S := Finset.univ.filter fun j : Fin ℓ ↦ IsCoprime (f j) h
      have hS_card : ℓ - δ ≤ S.card := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin ℓ))) (p := fun j ↦ IsCoprime (f j) h)
        have hcomp : (Finset.univ.filter fun j : Fin ℓ ↦ ¬ IsCoprime (f j) h).card = δ :=
          hδ_eq.symm ▸ rfl
        rw [Finset.card_univ, Fintype.card_fin, hcomp] at hpart
        change ℓ - δ ≤ S.card
        have hδ_le : δ ≤ ℓ := by
          rw [hδ_eq]
          exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin ℓ)
        have : S.card + δ = ℓ := hpart
        omega
      let s₀ : Fin T.card := ⟨0, hT_pos⟩
      let injMap : S × Fin n → Fin (ℓ * n) := fun p ↦
        finProdFinEquiv (p.1.1, (TauCeti.cyclicShiftPerm n ^ (T.orderEmbOfFin rfl s₀).1).symm p.2)
      have hinj : Function.Injective injMap := fun a b hab ↦ by
        have hp := Prod.ext_iff.mp (finProdFinEquiv.injective hab)
        exact Prod.ext (Subtype.ext hp.1) (Equiv.injective _ hp.2)
      have hsub : Finset.univ.image injMap ⊆
          Finset.univ.filter (fun idx : Fin (ℓ * n) ↦
            ∃ s : Fin T.card, y (finProdFinEquiv (s, idx)) ≠ 0) := by
        intro idx hidx; obtain ⟨⟨⟨j, hjS⟩, i⟩, _, rfl⟩ := Finset.mem_image.mp hidx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₀, ?_⟩
        rw [hy_eq s₀ _, permAct_apply, quasiCyclicPerm_pow_apply, Equiv.apply_symm_apply]
        exact hfull j (Finset.mem_filter.mp hjS).2 i
      have hcard_im : (Finset.univ.image injMap).card = S.card * n := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_coe, Fintype.card_fin]
      rw [blockWeight_def]
      exact le_trans (min_le_right _ _)
        ((Nat.mul_le_mul_right n hS_card).trans (hcard_im ▸ Finset.card_le_card hsub))
  refine ⟨hlow, fun hδ0 ↦ ?_, hsing, fun hδ_pos ↦ ?_⟩
  · have hgb_C := TauCeti.griesmerBound_le_card hC₀_ne
    rw [Fintype.card_fin] at hgb_C
    have hk_le_ln : r ≤ k := by
      have := natDegree_le_of_dvd hph₀ hh0; rw [hfin_C₀]; omega
    have hgb_le : TauCeti.griesmerBound (Fintype.card F) r d ≤ ℓ * n :=
      (TauCeti.griesmerBound_mono_middle hk_le_ln _ _).trans hgb_C
    rw [hδ0, Nat.sub_zero, min_eq_left hgb_le] at hlow
    exact hlow
  · refine le_min hsing ?_
    obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (hδ_eq ▸ hδ_pos)
    have hncop := (Finset.mem_filter.mp hj₁).2
    let d₁ := EuclideanDomain.gcd (f j₁) h
    have hd₁_f : d₁ ∣ f j₁ := EuclideanDomain.gcd_dvd_left (f j₁) h
    have hd₁_h : d₁ ∣ h := EuclideanDomain.gcd_dvd_right (f j₁) h
    have hd₁_pos : 0 < d₁.natDegree := by
      by_contra hle
      have hd₁0 : d₁ ≠ 0 := fun h0 ↦ hh0 (by simpa [h0] using hd₁_h)
      obtain ⟨u, hu⟩ := isUnit_of_natDegree_eq_zero hd₁0 (by omega)
      have hab := EuclideanDomain.gcd_eq_gcd_ab (f j₁) h
      exact hncop ⟨EuclideanDomain.gcdA (f j₁) h * (u⁻¹ : F[X]ˣ),
        EuclideanDomain.gcdB (f j₁) h * (u⁻¹ : F[X]ˣ), by
          calc EuclideanDomain.gcdA (f j₁) h * ↑u⁻¹ * f j₁ +
              EuclideanDomain.gcdB (f j₁) h * ↑u⁻¹ * h
              = (f j₁ * EuclideanDomain.gcdA (f j₁) h + h * EuclideanDomain.gcdB (f j₁) h) *
                ↑u⁻¹ := by ring
            _ = d₁ * ↑u⁻¹ := by rw [← hab]
            _ = 1 := by rw [← hu]; simp⟩
    obtain ⟨p₁, hp₁_irr, hp₁_d⟩ := exists_irreducible_of_natDegree_pos hd₁_pos
    obtain ⟨a₀, ha₀⟩ := dvd_trans hp₁_d hd₁_h
    let c := oneGenTypeIQuasiCyclicMap ℓ n g f a₀
    have hc_mem : c ∈ C₀ := ⟨a₀, rfl⟩
    have hc0 : c ≠ 0 := fun h0 ↦ by
      have hdvd_h := (oneGenTypeIQuasiCyclicMap_eq_zero_iff hgh hcop a₀).mp h0
      have ha₀0 : a₀ ≠ 0 := right_ne_zero_of_mul (ha₀ ▸ hh0)
      have hle := natDegree_le_of_dvd hdvd_h ha₀0
      have hp₁_pos : 0 < p₁.natDegree := hp₁_irr.natDegree_pos
      have hdeg_h := natDegree_mul hp₁_irr.ne_zero ha₀0
      rw [← ha₀] at hdeg_h; omega
    have hblk_j₁_zero : ∀ i : Fin n, c (finProdFinEquiv (j₁, i)) = 0 := fun i ↦ by
      dsimp only [c]; rw [oneGenTypeIQuasiCyclicMap_apply]
      obtain ⟨q₁, hq₁⟩ := dvd_trans hp₁_d hd₁_f
      have hdvd : X ^ n - 1 ∣ a₀ * (g * f j₁) := ⟨q₁, by
        calc a₀ * (g * f j₁) = a₀ * (g * (p₁ * q₁)) := by rw [hq₁]
          _ = g * (p₁ * a₀) * q₁ := by ring
          _ = (X ^ n - 1) * q₁ := by rw [← ha₀, hgh]⟩
      rw [(polyToCodeword_mod_eq_zero_iff_dvd _).mpr hdvd, Pi.zero_apply]
    obtain ⟨T₀, hT₀_card, _⟩ := finset_prefix_fin hrm
    refine (subBlockMinDist_le_of_mem (quasiCyclicPerm ℓ n) hc_mem hc0 hT₀_card
      (by omega)).trans ?_
    let S₀ : Finset (Fin (ℓ * n)) := Finset.univ.image
      (fun p : {j : Fin ℓ // j ≠ j₁} × Fin n ↦ finProdFinEquiv (p.1.1, p.2))
    have hsub : (Finset.univ.filter fun idx : Fin (ℓ * n) ↦
        ∃ t ∈ T₀, permAct (quasiCyclicPerm ℓ n ^ t.1) c idx ≠ 0) ⊆ S₀ := by
      intro idx hidx
      obtain ⟨_, t, _, hne⟩ := Finset.mem_filter.mp hidx
      rcases hpi : finProdFinEquiv.symm idx with ⟨j, i⟩
      have hidx_eq :=
        (finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi)
      have hj_ne : j ≠ j₁ := fun heq ↦ hne (by
        rw [hidx_eq, heq, permAct_apply, quasiCyclicPerm_pow_apply]; exact hblk_j₁_zero _)
      exact Finset.mem_image.mpr ⟨⟨⟨j, hj_ne⟩, i⟩, Finset.mem_univ _, hidx_eq.symm⟩
    have hcard_S₀ : S₀.card ≤ (ℓ - 1) * n := by
      refine (Finset.card_image_le).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hcard_sub : Fintype.card {j : Fin ℓ // j ≠ j₁} = ℓ - 1 := by
        rw [Fintype.card_subtype_compl (fun j : Fin ℓ ↦ j = j₁), Fintype.card_fin]
        simp
      rw [hcard_sub]
    exact (Finset.card_le_card hsub).trans hcard_S₀

end QuasiCyclicTypeIGRC

end Papers.arxiv_2511_15207
