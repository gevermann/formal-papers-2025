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

public import Papers.arxiv_2511_15207.QuasiCyclicGriesmer
public import Papers.arxiv_2511_15207.TypeIIBounds

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# 1-Generator Type-II Quasi-Cyclic Generalized Repetition Codes (Theorem 9)

SHDH and repaired SBDH lower bounds for $1$-generator Type-II quasi-cyclic codes and errata
counterexample for reducible parity-check polynomial `h` (`arXiv:2511.15207v1`, Section V.B).
-/

public section

open scoped Matrix
open Finset Matrix Polynomial

namespace Papers.arxiv_2511_15207

private lemma subBlockMinDist_le_card_of_mem {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    {C : TauCeti.LinearCode F (Fin (m * n))} (T : Finset (Fin m)) {w : Fin (m * n) → F}
    (hw : w ∈ C) {r₀ : Fin m} (hr₀ : r₀ ∈ T) {j₀ : Fin n}
    (hne : w (finProdFinEquiv (r₀, j₀)) ≠ 0) :
    subBlockMinDist C T.card ≤
      (Finset.univ.filter fun j : Fin n ↦ ∃ r ∈ T, w (finProdFinEquiv (r, j)) ≠ 0).card := by
  obtain ⟨s₀, hs₀⟩ : r₀ ∈ Set.range (T.orderEmbOfFin rfl) :=
    (Finset.range_orderEmbOfFin T rfl).symm ▸ hr₀
  let y : Fin (T.card * n) → F := fun idx ↦
    let p := finProdFinEquiv.symm idx; w (finProdFinEquiv (T.orderEmbOfFin rfl p.1, p.2))
  have hy_mem : y ∈ subBlockCodeFinset C T :=
    mem_subBlockCodeFinset.mpr ⟨w, hw, fun s j ↦ by dsimp only [y]; rw [Equiv.symm_apply_apply]⟩
  have hy_ne : y ≠ 0 := fun h0 ↦ hne <| by
    have hj := congrFun h0 (finProdFinEquiv (s₀, j₀))
    dsimp only [y, Pi.zero_apply] at hj; rwa [Equiv.symm_apply_apply, hs₀] at hj
  have hsub_ne : subBlockCodeFinset C T ≠ ⊥ :=
    fun hb ↦ hy_ne (by rwa [hb, Submodule.mem_bot] at hy_mem)
  refine (subBlockMinDist_le C rfl).trans
    (((le_blockMinDist_iff_blockWeight hsub_ne).mp le_rfl y hy_mem hy_ne).trans_eq ?_)
  rw [blockWeight_def]; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨T.orderEmbOfFin rfl s, T.orderEmbOfFin_mem rfl s,
      by dsimp only [y] at hs; rwa [Equiv.symm_apply_apply] at hs⟩,
    fun ⟨r, hr, hwr⟩ ↦ by
      obtain ⟨s, rfl⟩ : r ∈ Set.range (T.orderEmbOfFin rfl) :=
        (Finset.range_orderEmbOfFin T rfl).symm ▸ hr
      exact ⟨s, by dsimp only [y]; rwa [Equiv.symm_apply_apply]⟩⟩

private lemma zmod2_eq_ite_beq_c (x : ZMod 2) : x = if (x == 1) then 1 else 0 := by
  fin_cases x <;> rfl

private lemma zmod2_beq_one_eq_false_iff_c (x : ZMod 2) : (x == 1) = false ↔ x = 0 := by
  revert x; decide

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x <;> [exact absurd rfl h; rfl]

private lemma forall_fin3_ne_zero_zmod2 {P : (Fin 3 → ZMod 2) → Prop}
    (h : ∀ b₀ b₁ b₂ : Bool, (b₀ || b₁ || b₂) = true → P (fun i ↦ match i.1 with
      | 0 => if b₀ then 1 else 0 | 1 => if b₁ then 1 else 0 | _ => if b₂ then 1 else 0)) :
    ∀ u : Fin 3 → ZMod 2, u ≠ 0 → P u := fun u hu ↦ by
  have heq : u = fun i ↦ match i.1 with
      | 0 => if u 0 == 1 then 1 else 0 | 1 => if u 1 == 1 then 1 else 0
      | _ => if u 2 == 1 then 1 else 0 := by
    ext i; fin_cases i <;> exact zmod2_eq_ite_beq_c _
  rw [heq]; refine h (u 0 == 1) (u 1 == 1) (u 2 == 1) (by
    by_contra hf; simp only [Bool.not_eq_true, Bool.or_eq_false_iff, zmod2_beq_one_eq_false_iff_c]
      at hf; exact hu (by ext i; fin_cases i <;> simp [hf.1.1, hf.1.2, hf.2]))

private lemma forall_fin4_ne_zero_zmod2_c {P : (Fin 4 → ZMod 2) → Prop}
    (h : ∀ b₀ b₁ b₂ b₃ : Bool, (b₀ || b₁ || b₂ || b₃) = true → P (fun i ↦ match i.1 with
      | 0 => if b₀ then 1 else 0 | 1 => if b₁ then 1 else 0
      | 2 => if b₂ then 1 else 0 | _ => if b₃ then 1 else 0)) :
    ∀ u : Fin 4 → ZMod 2, u ≠ 0 → P u := fun u hu ↦ by
  have heq : u = fun i ↦ match i.1 with
      | 0 => if u 0 == 1 then 1 else 0 | 1 => if u 1 == 1 then 1 else 0
      | 2 => if u 2 == 1 then 1 else 0 | _ => if u 3 == 1 then 1 else 0 := by
    ext i; fin_cases i <;> exact zmod2_eq_ite_beq_c _
  rw [heq]; refine h (u 0 == 1) (u 1 == 1) (u 2 == 1) (u 3 == 1) (by
    by_contra hf; simp only [Bool.not_eq_true, Bool.or_eq_false_iff, zmod2_beq_one_eq_false_iff_c]
      at hf; exact hu (by ext i; fin_cases i <;> simp [hf.1.1.1, hf.1.1.2, hf.1.2, hf.2]))

private lemma forall_fin6_ne_zero_zmod2 {P : (Fin 6 → ZMod 2) → Prop}
    (h : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool, (b₀ || b₁ || b₂ || b₃ || b₄ || b₅) = true →
      P (fun i ↦ match i.1 with
        | 0 => if b₀ then 1 else 0 | 1 => if b₁ then 1 else 0 | 2 => if b₂ then 1 else 0
        | 3 => if b₃ then 1 else 0 | 4 => if b₄ then 1 else 0 | _ => if b₅ then 1 else 0)) :
    ∀ u : Fin 6 → ZMod 2, u ≠ 0 → P u := fun u hu ↦ by
  have heq : u = fun i ↦ match i.1 with
      | 0 => if u 0 == 1 then 1 else 0 | 1 => if u 1 == 1 then 1 else 0
      | 2 => if u 2 == 1 then 1 else 0 | 3 => if u 3 == 1 then 1 else 0
      | 4 => if u 4 == 1 then 1 else 0 | _ => if u 5 == 1 then 1 else 0 := by
    ext i; fin_cases i <;> exact zmod2_eq_ite_beq_c _
  rw [heq]; refine h (u 0 == 1) (u 1 == 1) (u 2 == 1) (u 3 == 1) (u 4 == 1) (u 5 == 1) (by
    by_contra hf; simp only [Bool.not_eq_true, Bool.or_eq_false_iff, zmod2_beq_one_eq_false_iff_c]
      at hf; exact hu (by ext i; fin_cases i <;>
        simp [hf.1.1.1.1.1, hf.1.1.1.1.2, hf.1.1.1.2, hf.1.1.2, hf.1.2, hf.2]))


/-! ### 1-Generator Type-II Quasi-Cyclic Codes, Theorem 9, and Counterexample -/

section OneGenQuasiCyclicTypeII

private lemma poly_mod_eq_of_dvd_sub {F : Type*} [Field F] {p r M : F[X]} (hM : M ≠ 0)
    (hdvd : M ∣ p - r) (hdeg : r.degree < M.degree) : p % M = r :=
  eq_of_sub_eq_zero <| Polynomial.eq_zero_of_dvd_of_degree_lt (p := M)
    (by
      have h1 : M ∣ p - p % M := ⟨p / M, (eq_sub_of_add_eq (EuclideanDomain.div_add_mod p M)).symm⟩
      have heq : p % M - r = (p - r) - (p - p % M) := by ring
      rw [heq]; exact dvd_sub hdvd h1)
    ((Polynomial.degree_sub_le _ _).trans_lt (max_lt (Polynomial.degree_mod_lt _ hM) hdeg))

private lemma poly_mod_add {F : Type*} [Field F] (p q M : F[X]) :
    (p + q) % M = p % M + q % M := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp [EuclideanDomain.mod_zero]
  · refine poly_mod_eq_of_dvd_sub hM0 ?_ ((Polynomial.degree_add_le _ _).trans_lt
      (max_lt (Polynomial.degree_mod_lt _ hM0) (Polynomial.degree_mod_lt _ hM0)))
    have h1 : M ∣ p - p % M := ⟨p / M, (eq_sub_of_add_eq (EuclideanDomain.div_add_mod p M)).symm⟩
    have h2 : M ∣ q - q % M := ⟨q / M, (eq_sub_of_add_eq (EuclideanDomain.div_add_mod q M)).symm⟩
    have heq : (p + q) - (p % M + q % M) = (p - p % M) + (q - q % M) := by ring
    rw [heq]; exact dvd_add h1 h2

private lemma poly_mod_smul {F : Type*} [Field F] (c : F) (p M : F[X]) :
    (c • p) % M = c • (p % M) := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp [EuclideanDomain.mod_zero]
  · refine poly_mod_eq_of_dvd_sub hM0 ?_ ?_
    · simp only [Polynomial.smul_eq_C_mul, ← mul_sub]
      exact dvd_mul_of_dvd_right
        ⟨p / M, (eq_sub_of_add_eq (EuclideanDomain.div_add_mod p M)).symm⟩ (C c)
    · rw [Polynomial.smul_eq_C_mul]
      calc (C c * (p % M)).degree ≤ (C c).degree + (p % M).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (p % M).degree := add_le_add Polynomial.degree_C_le le_rfl
        _ < M.degree := by rw [zero_add]; exact Polynomial.degree_mod_lt _ hM0

/-- Encoding `F`-linear map `a ↦ (polyToCodeword n ((a * f_0 * g) % (X^n - 1)), ...)` of a
$1$-generator quasi-cyclic code of index `m` and co-index `n`. -/
noncomputable def oneGenTypeIIQuasiCyclicMap (F : Type*) [Field F] (m n : ℕ) (g : F[X])
    (f : Fin m → F[X]) : F[X] →ₗ[F] (Fin (m * n) → F) where
  toFun a idx :=
    let p := finProdFinEquiv.symm idx
    TauCeti.polyToCodeword n ((a * f p.1 * g) % (X ^ n - 1)) p.2
  map_add' _ _ := funext fun _ ↦ by dsimp only; rw [add_mul, add_mul, poly_mod_add, map_add]; rfl
  map_smul' _ _ := funext fun _ ↦ by
    dsimp only; rw [smul_mul_assoc, smul_mul_assoc, poly_mod_smul, map_smul]; rfl

/-- Definitional expansion of `oneGenTypeIIQuasiCyclicMap`. -/
theorem oneGenTypeIIQuasiCyclicMap_def (F : Type*) [Field F] (m n : ℕ) (g : F[X])
    (f : Fin m → F[X]) (a : F[X]) :
    oneGenTypeIIQuasiCyclicMap F m n g f a = fun idx ↦
      let p := finProdFinEquiv.symm idx
      TauCeti.polyToCodeword n ((a * f p.1 * g) % (X ^ n - 1)) p.2 := by rfl

/-- Evaluation of `oneGenTypeIIQuasiCyclicMap` on `finProdFinEquiv (s, j)`. -/
@[simp, grind =] theorem oneGenTypeIIQuasiCyclicMap_apply (F : Type*) [Field F] (m n : ℕ)
    (g : F[X]) (f : Fin m → F[X]) (a : F[X]) (s : Fin m) (j : Fin n) :
    oneGenTypeIIQuasiCyclicMap F m n g f a (finProdFinEquiv (s, j)) =
      TauCeti.polyToCodeword n ((a * f s * g) % (X ^ n - 1)) j := by
  simp only [oneGenTypeIIQuasiCyclicMap_def, Equiv.symm_apply_apply]

/-- $1$-generator Type-II quasi-cyclic code with generator tuple `(f_0 g, ..., f_{m-1} g)`. -/
noncomputable def oneGenTypeIIQuasiCyclicCode {F : Type*} [Field F] (m n : ℕ) (g : F[X])
    (f : Fin m → F[X]) : TauCeti.LinearCode F (Fin (m * n)) :=
  LinearMap.range (oneGenTypeIIQuasiCyclicMap F m n g f)

/-- Definitional expansion of `oneGenTypeIIQuasiCyclicCode`. -/
theorem oneGenTypeIIQuasiCyclicCode_def {F : Type*} [Field F] (m n : ℕ) (g : F[X])
    (f : Fin m → F[X]) :
    oneGenTypeIIQuasiCyclicCode m n g f =
      LinearMap.range (oneGenTypeIIQuasiCyclicMap F m n g f) := by rfl

/-- Membership characterization for `oneGenTypeIIQuasiCyclicCode`. -/
@[simp, grind =] theorem mem_oneGenTypeIIQuasiCyclicCode {F : Type*} [Field F] {m n : ℕ}
    {g : F[X]} {f : Fin m → F[X]} {w : Fin (m * n) → F} :
    w ∈ oneGenTypeIIQuasiCyclicCode m n g f ↔
      ∃ a : F[X], oneGenTypeIIQuasiCyclicMap F m n g f a = w := LinearMap.mem_range

private lemma qc_block_mem_cyclicCode {F : Type*} [Field F] {n : ℕ} [NeZero n] {g : F[X]}
    (hg : g ∣ X ^ n - 1) (p : F[X]) :
    TauCeti.polyToCodeword n ((p * g) % (X ^ n - 1)) ∈ TauCeti.cyclicCodeOfGenPoly n g := by
  set M : F[X] := X ^ n - 1
  have hM0 : M ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one dvd_rfl
  have hdeg : ((p * g) % M).degree < (n : WithBot ℕ) := (Polynomial.degree_mod_lt _ hM0).trans_eq
    (by simpa only [M, C_1] using Polynomial.degree_X_pow_sub_C (NeZero.pos n) (1 : F))
  have hdvd_diff : g ∣ p * g - (p * g) % M := dvd_trans hg
    ⟨(p * g) / M, (eq_sub_of_add_eq (EuclideanDomain.div_add_mod (p * g) M)).symm⟩
  exact TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg
    (sub_sub_cancel (p * g) ((p * g) % M) ▸ dvd_sub (dvd_mul_left g p) hdvd_diff)

private lemma qc_block_eq_zero_iff_dvd {F : Type*} [Field F] {n : ℕ} [NeZero n] {g h : F[X]}
    (hgh : g * h = X ^ n - 1) {p : F[X]} (hcop : IsCoprime p h) (a : F[X]) :
    TauCeti.polyToCodeword n ((a * p * g) % (X ^ n - 1)) = 0 ↔ h ∣ a := by
  set M : F[X] := X ^ n - 1
  have hM0 : M ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one dvd_rfl
  have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨h, hgh.symm⟩
  have hdeg : ((a * p * g) % M).degree < (n : WithBot ℕ) :=
    (Polynomial.degree_mod_lt _ hM0).trans_eq
      (by simpa only [M, C_1] using Polynomial.degree_X_pow_sub_C (NeZero.pos n) (1 : F))
  have hzero_iff : TauCeti.polyToCodeword n ((a * p * g) % M) = 0 ↔ (a * p * g) % M = 0 :=
    ⟨fun h0 ↦ by rw [← TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hdeg, h0, map_zero],
      fun h0 ↦ by rw [h0, map_zero]⟩
  rw [hzero_iff, EuclideanDomain.mod_eq_zero,
    show M = g * h from hgh.symm, show a * p * g = g * (a * p) by ring, mul_dvd_mul_iff_left hg0]
  exact ⟨fun hd ↦ hcop.symm.dvd_of_dvd_mul_right hd, fun hd ↦ dvd_mul_of_dvd_left hd p⟩

private lemma qc_map_mod_h {F : Type*} [Field F] {m n : ℕ} {g h : F[X]}
    (hgh : g * h = X ^ n - 1) (f : Fin m → F[X]) (a : F[X]) :
    oneGenTypeIIQuasiCyclicMap F m n g f (a % h) = oneGenTypeIIQuasiCyclicMap F m n g f a := by
  have hdiff : oneGenTypeIIQuasiCyclicMap F m n g f (a - a % h) = 0 := by
    obtain ⟨q, hq⟩ : h ∣ a - a % h :=
      ⟨a / h, (eq_sub_of_add_eq (EuclideanDomain.div_add_mod a h)).symm⟩
    ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨s, j⟩
    rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
      oneGenTypeIIQuasiCyclicMap_apply, Pi.zero_apply,
      EuclideanDomain.mod_eq_zero.mpr ⟨q * f s, by rw [hq, ← hgh]; ring⟩, map_zero, Pi.zero_apply]
  rw [← sub_eq_zero, ← map_sub, show a % h - a = -(a - a % h) by ring, map_neg, hdiff, neg_zero]

/-- Dimension of a $1$-generator Type-II quasi-cyclic code (`1 ≤ m`, `g * h = X^n - 1`, and
`∀ s, IsCoprime (f s) h`): `Module.finrank F (oneGenTypeIIQuasiCyclicCode m n g f) = h.natDegree`
(`= n - g.natDegree`). -/
theorem finrank_oneGenTypeIIQuasiCyclicCode {F : Type*} [Field F] {m n : ℕ} [NeZero n]
    (hm : 1 ≤ m) {g h : F[X]} (hgh : g * h = X ^ n - 1) {f : Fin m → F[X]}
    (hcop : ∀ s : Fin m, IsCoprime (f s) h) :
    Module.finrank F (oneGenTypeIIQuasiCyclicCode m n g f) = h.natDegree ∧
      h.natDegree = n - g.natDegree := by
  have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨h, hgh.symm⟩
  have hh0 : h ≠ 0 := right_ne_zero_of_mul (hgh.symm ▸ TauCeti.ne_zero_of_dvd_X_pow_sub_one dvd_rfl)
  have hdeg_sum : g.natDegree + h.natDegree = n := by
    rw [← Polynomial.natDegree_mul hg0 hh0, hgh]
    simpa only [C_1] using Polynomial.natDegree_X_pow_sub_C (n := n) (a := (1 : F))
  let φ := (oneGenTypeIIQuasiCyclicMap F m n g f).domRestrict (Polynomial.degreeLT F h.natDegree)
  have hrange : LinearMap.range φ = oneGenTypeIIQuasiCyclicCode m n g f := by
    ext w; rw [LinearMap.mem_range, mem_oneGenTypeIIQuasiCyclicCode]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨a.1, ha⟩, fun ⟨a, ha⟩ ↦ ?_⟩
    rcases eq_or_ne h.natDegree 0 with hk0 | hk_pos
    · have hC := Polynomial.eq_C_of_natDegree_eq_zero hk0
      have hh_unit : IsUnit h := hC ▸ Polynomial.isUnit_C.mpr
        (Ne.isUnit fun h0 ↦ hh0 (by rw [hC, h0, map_zero]))
      refine ⟨0, by rw [map_zero, ← ha]; ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨s, j⟩
                    rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans
                      (congrArg finProdFinEquiv hpi), oneGenTypeIIQuasiCyclicMap_apply,
                      (qc_block_eq_zero_iff_dvd hgh (hcop s) a).mpr hh_unit.dvd, Pi.zero_apply,
                      Pi.zero_apply]⟩
    · exact ⟨⟨a % h, Polynomial.mem_degreeLT.mpr ((Polynomial.degree_mod_lt a hh0).trans_eq
        (Polynomial.degree_eq_natDegree hh0))⟩, (qc_map_mod_h hgh f a).trans ha⟩
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
    by_contra ha0
    have ha_ne : a.1 ≠ 0 := fun h0 ↦ ha0 (Subtype.ext h0)
    have hblk0 : TauCeti.polyToCodeword n ((a.1 * f ⟨0, hm⟩ * g) % (X ^ n - 1)) = 0 :=
      funext fun j ↦ by simpa [φ] using congrFun ha (finProdFinEquiv (⟨0, hm⟩, j))
    have hdvd : h ∣ a.1 := (qc_block_eq_zero_iff_dvd hgh (hcop ⟨0, hm⟩) a.1).mp hblk0
    have hlt := (Polynomial.natDegree_lt_iff_degree_lt ha_ne).mpr (Polynomial.mem_degreeLT.mp a.2)
    have hle := Polynomial.natDegree_le_of_dvd hdvd ha_ne; omega
  rw [← hrange, LinearMap.finrank_range_of_inj hinj,
    (Polynomial.degreeLTEquiv F h.natDegree).finrank_eq, Module.finrank_fin_fun]
  exact ⟨rfl, by omega⟩

/-- Projecting `oneGenTypeIIQuasiCyclicCode m n g f` onto any single block `s : Fin m` recovers the
base cyclic code `cyclicCodeOfGenPoly n g` whenever `IsCoprime (f s) h`. -/
theorem map_blockProj_oneGenTypeIIQuasiCyclicCode {F : Type*} [Field F] {m n : ℕ} [NeZero n]
    {g h : F[X]} (hgh : g * h = X ^ n - 1) {f : Fin m → F[X]}
    (hcop : ∀ t : Fin m, IsCoprime (f t) h) (s : Fin m) :
    (oneGenTypeIIQuasiCyclicCode m n g f).map (blockProj F m n s) =
      TauCeti.cyclicCodeOfGenPoly n g := by
  set C := oneGenTypeIIQuasiCyclicCode m n g f
  have hm : 1 ≤ m := by have := s.2; omega
  have hle : C.map (blockProj F m n s) ≤ TauCeti.cyclicCodeOfGenPoly n g := by
    rintro c ⟨w, hw, rfl⟩; obtain ⟨a, rfl⟩ := mem_oneGenTypeIIQuasiCyclicCode.mp hw
    rw [show blockProj F m n s (oneGenTypeIIQuasiCyclicMap F m n g f a) =
      TauCeti.polyToCodeword n ((a * f s * g) % (X ^ n - 1)) by
        ext j; rw [blockProj_apply, oneGenTypeIIQuasiCyclicMap_apply]]
    exact qc_block_mem_cyclicCode ⟨h, hgh.symm⟩ (a * f s)
  have hinj : Function.Injective ((blockProj F m n s).domRestrict C) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨w, hw⟩ hw0 ↦ Subtype.ext <| by
      obtain ⟨a, rfl⟩ := mem_oneGenTypeIIQuasiCyclicCode.mp hw
      change oneGenTypeIIQuasiCyclicMap F m n g f a = 0
      have hblk : TauCeti.polyToCodeword n ((a * f s * g) % (X ^ n - 1)) = 0 := funext fun j ↦ by
        simpa [blockProj_apply] using congrFun hw0 j
      have hdvd : h ∣ a := (qc_block_eq_zero_iff_dvd hgh (hcop s) a).mp hblk
      ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨t, j⟩
      rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
        oneGenTypeIIQuasiCyclicMap_apply, (qc_block_eq_zero_iff_dvd hgh (hcop t) a).mpr hdvd,
        Pi.zero_apply, Pi.zero_apply]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hmap_eq : C.map (blockProj F m n s) = LinearMap.range ((blockProj F m n s).domRestrict C) :=
    by ext c; simp [Submodule.mem_map]
  obtain ⟨hdim, hdeg⟩ := finrank_oneGenTypeIIQuasiCyclicCode hm hgh hcop
  rw [hmap_eq, LinearMap.finrank_range_of_inj hinj, hdim, hdeg,
    TauCeti.finrank_cyclicCodeOfGenPoly ⟨h, hgh.symm⟩]

/-- Every nonempty sub-block code of `oneGenTypeIIQuasiCyclicCode m n g f` has dimension
`h.natDegree`. -/
theorem finrank_subBlockCodeFinset_oneGenTypeIIQuasiCyclicCode {F : Type*} [Field F] {m n : ℕ}
    [NeZero n] {g h : F[X]} (hgh : g * h = X ^ n - 1) {f : Fin m → F[X]}
    (hcop : ∀ s : Fin m, IsCoprime (f s) h) {T : Finset (Fin m)} (hT : 1 ≤ T.card) :
    Module.finrank F (subBlockCodeFinset (oneGenTypeIIQuasiCyclicCode m n g f) T) =
      h.natDegree := by
  set C := oneGenTypeIIQuasiCyclicCode m n g f
  have hm : 1 ≤ m := hT.trans ((Finset.card_le_univ T).trans_eq (Fintype.card_fin m))
  obtain ⟨hdim, hdeg⟩ := finrank_oneGenTypeIIQuasiCyclicCode hm hgh hcop
  have hle : Module.finrank F (subBlockCodeFinset C T) ≤ h.natDegree := by
    rw [subBlockCodeFinset_def, subBlockCode_def, ← hdim]; exact Submodule.finrank_map_le _ C
  let s₀ : Fin T.card := ⟨0, hT⟩; let r₀ : Fin m := T.orderEmbOfFin rfl s₀
  have hproj_eq : (subBlockCodeFinset C T).map (blockProj F T.card n s₀) =
      C.map (blockProj F m n r₀) := by
    ext c; simp only [Submodule.mem_map, mem_subBlockCodeFinset]
    refine ⟨fun ⟨y, ⟨w, hw, hwy⟩, hyc⟩ ↦ ⟨w, hw, by ext j; rw [← hyc, blockProj_apply,
      blockProj_apply, hwy]⟩, fun ⟨w, hw, hwc⟩ ↦ ?_⟩
    refine ⟨fun idx ↦ let p := finProdFinEquiv.symm idx
      w (finProdFinEquiv (T.orderEmbOfFin rfl p.1, p.2)), ⟨w, hw, fun s j ↦ by
        dsimp only; rw [Equiv.symm_apply_apply]⟩, ?_⟩
    ext j; rw [← hwc, blockProj_apply, blockProj_apply]; dsimp only; rw [Equiv.symm_apply_apply]
  have h1 := Submodule.finrank_map_le (blockProj F T.card n s₀) (subBlockCodeFinset C T)
  rw [hproj_eq, map_blockProj_oneGenTypeIIQuasiCyclicCode hgh hcop r₀,
    TauCeti.finrank_cyclicCodeOfGenPoly ⟨h, hgh.symm⟩, ← hdeg] at h1
  exact le_antisymm hle h1

private lemma subBlockCodeFinset_oneGenQC_ne_bot {F : Type*} [Field F] {m n : ℕ} [NeZero n]
    {g h : F[X]} (hgh : g * h = X ^ n - 1) (hbot : TauCeti.cyclicCodeOfGenPoly n g ≠ ⊥)
    {f : Fin m → F[X]} (hcop : ∀ s : Fin m, IsCoprime (f s) h)
    {T : Finset (Fin m)} (hT : 1 ≤ T.card) :
    subBlockCodeFinset (oneGenTypeIIQuasiCyclicCode m n g f) T ≠ ⊥ := fun hb ↦ hbot <| by
  have hm : 1 ≤ m := hT.trans ((Finset.card_le_univ T).trans_eq (Fintype.card_fin m))
  have hd1 := finrank_subBlockCodeFinset_oneGenTypeIIQuasiCyclicCode hgh hcop hT
  rw [hb, finrank_bot] at hd1
  exact Submodule.finrank_eq_zero.mp <| by
    rw [TauCeti.finrank_cyclicCodeOfGenPoly ⟨h, hgh.symm⟩,
      ← (finrank_oneGenTypeIIQuasiCyclicCode hm hgh hcop).2, ← hd1]

/-- **Theorem 9 Part A — Unconditional SHDH lower bound for $1$-generator Type-II quasi-cyclic
codes**: if `g * h = X^n - 1` (`n ≠ 0`) and
`∀ s : Fin m, IsCoprime (f s) h`, then for every `1 ≤ r ≤ m`,
`r * (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist ≤
  subHammingMinDist (oneGenTypeIIQuasiCyclicCode m n g f) r`. -/
theorem subHammingMinDist_oneGenTypeIIQuasiCyclic_ge
    {F : Type*} [Field F] [DecidableEq F] {m n : ℕ} [NeZero n] {g h : F[X]}
    (hgh : g * h = X ^ n - 1) {f : Fin m → F[X]} (hcop : ∀ s : Fin m, IsCoprime (f s) h)
    {r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ m) :
    r * (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist ≤
      subHammingMinDist (oneGenTypeIIQuasiCyclicCode m n g f) r := by
  set C_base := TauCeti.cyclicCodeOfGenPoly n g
  set C := oneGenTypeIIQuasiCyclicCode m n g f
  by_cases hbot : C_base = ⊥
  · rw [Set.hammingMinDist_eq_zero_of_subsingleton
      (hbot ▸ Set.subsingleton_of_forall_eq 0 fun _ hx ↦ hx), mul_zero]; exact Nat.zero_le _
  · rw [le_subHammingMinDist_iff hr_le]; intro T hTr
    have hsub_ne : (subBlockCodeFinset C T).toAddSubgroup ≠ ⊥ := fun hb ↦
      subBlockCodeFinset_oneGenQC_ne_bot hgh hbot hcop (by omega : 1 ≤ T.card)
        (Submodule.toAddSubgroup_injective (hb.trans Submodule.bot_toAddSubgroup.symm))
    refine (Set.le_hammingMinDist_iff_hammingNorm hsub_ne).mpr fun y hy hy0 ↦ ?_
    obtain ⟨w, hwC, hwy⟩ := mem_subBlockCodeFinset.mp (hy : y ∈ subBlockCodeFinset C T)
    obtain ⟨a, rfl⟩ := mem_oneGenTypeIIQuasiCyclicCode.mp hwC
    have hnot_dvd : ¬ (h ∣ a) := fun hdvd ↦ hy0 <| by
      ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨s, j⟩
      rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
        ← hwy s j, oneGenTypeIIQuasiCyclicMap_apply,
        (qc_block_eq_zero_iff_dvd hgh (hcop _) a).mpr hdvd, Pi.zero_apply, Pi.zero_apply]
    have hnorm_sum : hammingNorm y =
        ∑ s : Fin T.card, hammingNorm (fun j : Fin n ↦ y (finProdFinEquiv (s, j))) := by
      rw [hammingNorm, Finset.card_filter, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [hammingNorm, Finset.card_filter]
    rw [show r * (C_base : Set (Fin n → F)).hammingMinDist =
      ∑ _s : Fin T.card, (C_base : Set (Fin n → F)).hammingMinDist by simp [hTr], hnorm_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    let idx_s := T.orderEmbOfFin rfl s
    rw [show (fun j : Fin n ↦ y (finProdFinEquiv (s, j))) =
      TauCeti.polyToCodeword n ((a * f idx_s * g) % (X ^ n - 1)) by
        ext j; rw [← hwy s j, oneGenTypeIIQuasiCyclicMap_apply]]
    exact Set.hammingMinDist_le_hammingNorm C_base.zero_mem
      (qc_block_mem_cyclicCode ⟨h, hgh.symm⟩ (a * f idx_s))
      (fun h0 ↦ hnot_dvd ((qc_block_eq_zero_iff_dvd hgh (hcop idx_s) a).mp h0))

/-- **Theorem 9 Part B — Repaired SBDH lower bound for $1$-generator Type-II quasi-cyclic codes**
(`\label{The_lowerbound_QC}`, repaired): if `g * h = X^n - 1` (`n ≠ 0`),
`∀ s : Fin m, IsCoprime (f s) h`, and `f` is `F`-linearly independent modulo `⟨p⟩` for every
irreducible divisor `p ∣ h`, then for every `1 ≤ r ≤ m`,
`griesmerBound q r (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist ≤
  subBlockMinDist (oneGenTypeIIQuasiCyclicCode m n g f) r`. -/
theorem subBlockMinDist_oneGenTypeIIQuasiCyclic_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ} [NeZero n] {g h : F[X]}
    (hgh : g * h = X ^ n - 1) {f : Fin m → F[X]} (hcop : ∀ s : Fin m, IsCoprime (f s) h)
    (hlin : ∀ p : F[X], Irreducible p → p ∣ h →
      LinearIndependent F (fun s : Fin m ↦ Ideal.Quotient.mk (Ideal.span {p}) (f s)))
    {r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ m) :
    TauCeti.griesmerBound (Fintype.card F) r
        (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist ≤
      subBlockMinDist (oneGenTypeIIQuasiCyclicCode m n g f) r := by
  set C_base := TauCeti.cyclicCodeOfGenPoly n g
  set C := oneGenTypeIIQuasiCyclicCode m n g f
  by_cases hbot : C_base = ⊥
  · rw [Set.hammingMinDist_eq_zero_of_subsingleton
      (hbot ▸ Set.subsingleton_of_forall_eq 0 fun _ hx ↦ hx), TauCeti.griesmerBound_zero_right]
    exact Nat.zero_le _
  · rw [le_subBlockMinDist_iff hr_le]; intro T hTr
    have hsub_ne := subBlockCodeFinset_oneGenQC_ne_bot hgh hbot hcop (by omega : 1 ≤ T.card)
    rw [le_blockMinDist_iff_blockWeight hsub_ne]; intro y hy hy0
    obtain ⟨w, hwC, hwy⟩ := mem_subBlockCodeFinset.mp hy
    obtain ⟨a, rfl⟩ := mem_oneGenTypeIIQuasiCyclicCode.mp hwC
    have ha_ndvd : ¬ (h ∣ a) := fun hdvd ↦ hy0 <| by
      ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨s, j⟩
      rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
        ← hwy s j, oneGenTypeIIQuasiCyclicMap_apply,
        (qc_block_eq_zero_iff_dvd hgh (hcop _) a).mpr hdvd, Pi.zero_apply, Pi.zero_apply]
    let v : Fin T.card → Fin n → F :=
      fun s ↦ TauCeti.polyToCodeword n ((a * f (T.orderEmbOfFin rfl s) * g) % (X ^ n - 1))
    have hv_li : LinearIndependent F v :=
      (linearIndependent_qc_blocks hgh f hlin ha_ndvd).comp
        (T.orderEmbOfFin rfl) (T.orderEmbOfFin rfl).injective
    have hbound := griesmerBound_le_card_supportUnion_finset C_base v
      (fun s ↦ qc_block_mem_cyclicCode ⟨h, hgh.symm⟩ (a * f (T.orderEmbOfFin rfl s))) hv_li
    have hsupp : (Finset.univ.filter fun j : Fin n ↦ ∃ s : Fin T.card, v s j ≠ 0).card =
        blockWeight T.card n y := by
      rw [blockWeight_def]; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact exists_congr fun s ↦ by rw [← hwy s j, oneGenTypeIIQuasiCyclicMap_apply]
    rw [← hTr]; exact hbound.trans_eq hsupp

/-- Strict-degree specialization of `subBlockMinDist_oneGenTypeIIQuasiCyclic_ge`. -/
theorem subBlockMinDist_oneGenTypeIIQuasiCyclic_ge_of_strictMono_deg
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ} [NeZero n] {g h : F[X]}
    (hgh : g * h = X ^ n - 1) {f : Fin m → F[X]} (hcop : ∀ s : Fin m, IsCoprime (f s) h)
    (hf0 : ∀ s : Fin m, f s ≠ 0) (hf_mono : StrictMono fun s : Fin m ↦ (f s).natDegree)
    (hf_lt : ∀ p : F[X], Irreducible p → p ∣ h → ∀ s : Fin m, (f s).natDegree < p.natDegree)
    {r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ m) :
    TauCeti.griesmerBound (Fintype.card F) r
        (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist ≤
      subBlockMinDist (oneGenTypeIIQuasiCyclicCode m n g f) r :=
  subBlockMinDist_oneGenTypeIIQuasiCyclic_ge hgh hcop
    (forall_irred_dvd_linearIndependent_of_strictMono_deg hf0 hf_mono hf_lt) hr_pos hr_le

private lemma hammingMinDist_generatedBy_eq_c {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (d : ℕ) {i₀ : Fin k} (h0 : G.row i₀ ≠ 0)
    (hd1 : hammingNorm (G.row i₀) = d)
    (hd2 : ∀ u : Fin k → ZMod 2, u ≠ 0 → d ≤ hammingNorm (u ᵥ* G)) :
    (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist = d := by
  have hne : G.generatedBy.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have hm : G.row i₀ ∈ G.generatedBy := Matrix.row_mem_generatedBy G i₀
    rw [← Submodule.mem_toAddSubgroup, hbot, AddSubgroup.mem_bot] at hm; exact h0 hm
  refine le_antisymm ((Set.hammingMinDist_le_hammingNorm G.generatedBy.zero_mem
    (Matrix.row_mem_generatedBy G i₀) h0).trans_eq hd1)
    ((Set.le_hammingMinDist_iff_hammingNorm hne).mpr fun x hx hx0 ↦ ?_)
  obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp (hx : x ∈ G.generatedBy)
  exact hd2 u (fun h ↦ hx0 (by simp [h]))

private lemma counterexample_thm9_base_dist :
    let g : (ZMod 2)[X] := X ^ 9 + X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1
    (TauCeti.cyclicCodeOfGenPoly 15 g : Set (Fin 15 → ZMod 2)).hammingMinDist = 6 := by
  intro g
  have htwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  let h : (ZMod 2)[X] := X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + 1
  have hgh : g * h = X ^ 15 - 1 := by
    dsimp only [g, h]
    linear_combination (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + 2 * X ^ 9 + 2 * X ^ 8 +
      X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + 1) * htwo
  have hg_deg : g.natDegree = 9 := by dsimp [g]; compute_degree!
  let G_cyc : Matrix (Fin 6) (Fin 15) (ZMod 2) := Matrix.of fun i j ↦
    if i.1 ≤ j.1 ∧ (j.1 - i.1 = 0 ∨ j.1 - i.1 = 3 ∨ j.1 - i.1 = 4 ∨
        j.1 - i.1 = 5 ∨ j.1 - i.1 = 8 ∨ j.1 - i.1 = 9) then 1 else 0
  have hGcyc_li : LinearIndependent (ZMod 2) G_cyc.row :=
    Fintype.linearIndependent_iff.mpr fun u hu ↦ by
      have h0 : u 0 = 0 := by simpa [G_cyc, Fin.sum_univ_six] using congrFun hu 0
      have h1 : u 1 = 0 := by simpa [G_cyc, Fin.sum_univ_six, h0] using congrFun hu 1
      have h2 : u 2 = 0 := by simpa [G_cyc, Fin.sum_univ_six, h0, h1] using congrFun hu 2
      have h3 : u 3 = 0 := by simpa [G_cyc, Fin.sum_univ_six, h0, h1, h2] using congrFun hu 3
      have h4 : u 4 = 0 := by simpa [G_cyc, Fin.sum_univ_six, h0, h1, h2, h3] using congrFun hu 4
      have h5 : u 5 = 0 := by
        simpa [G_cyc, Fin.sum_univ_six, h0, h1, h2, h3, h4] using congrFun hu 5
      intro i; fin_cases i <;> assumption
  have hGcyc_sub : G_cyc.generatedBy ≤ TauCeti.cyclicCodeOfGenPoly 15 g := by
    rw [Matrix.generatedBy_def, LinearMap.range_le_iff_comap, Submodule.eq_top_iff']
    intro u; rw [Submodule.mem_comap]; change u ᵥ* G_cyc ∈ _
    rw [show u ᵥ* G_cyc = ∑ i : Fin 6, u i • G_cyc.row i by
      ext j; simp [Matrix.vecMul_apply, dotProduct, Matrix.row_apply]]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    rw [show G_cyc.row i = TauCeti.polyToCodeword 15 (X ^ i.1 * g) by
      ext j; rw [Matrix.row_apply, TauCeti.polyToCodeword_apply]
      fin_cases i <;> fin_cases j <;> simp [G_cyc, g, Polynomial.coeff_X_pow_mul',
        Polynomial.coeff_one]]
    exact TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
      (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
        (Polynomial.natDegree_mul_le.trans_lt (by rw [Polynomial.natDegree_X_pow, hg_deg]; omega))))
      (dvd_mul_left g (X ^ i.1))
  have hGcyc_eq : G_cyc.generatedBy = TauCeti.cyclicCodeOfGenPoly 15 g := by
    refine Submodule.eq_of_le_of_finrank_eq hGcyc_sub ?_
    have h1 : Module.finrank (ZMod 2) G_cyc.generatedBy = 6 := by
      rw [Matrix.generatedBy_def, LinearMap.finrank_range_of_inj]
      · simp
      · exact (injective_iff_map_eq_zero _).mpr fun u hu ↦
          funext (Fintype.linearIndependent_iff.mp hGcyc_li u (funext fun j ↦ by
            simpa [Matrix.vecMul_apply, dotProduct] using congrFun hu j))
    rw [h1, TauCeti.finrank_cyclicCodeOfGenPoly ⟨h, hgh.symm⟩, hg_deg]
  rw [← hGcyc_eq]
  exact hammingMinDist_generatedBy_eq_c G_cyc 6 (i₀ := 0)
    (fun hc ↦ absurd (congrFun hc 0) (by decide)) (by decide)
    (forall_fin6_ne_zero_zmod2 fun b₀ b₁ b₂ b₃ b₄ b₅ _ ↦ by
      cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> cases b₅ <;>
        first | contradiction | decide)

/-- **Errata counterexample to bare Theorem 9**: over `ZMod 2` at
`n = 15`, `g = X^9 + X^8 + X^5 + X^4 + X^3 + 1` generates a `[15, 6, 6]_2` cyclic code `C_base`
with `X^15 - 1 = g * h` (`h = (X^2 + X + 1)(X^4 + X + 1)`), and `f = ![X, X^4 + 1]` (`m = 2 ≤ 6`)
satisfies `StrictMono (fun s ↦ (f s).natDegree)`, `∀ s, (f s).natDegree < h.natDegree`, and
`∀ s, IsCoprime (f s) h`, yet `(X^2 + X + 1) * (f 0 + f 1) = h` produces a nonzero codeword of
block weight `8 < 9 = griesmerBound 2 2 6`. -/
theorem counterexample_theorem9_reducible_h :
    let g : (ZMod 2)[X] := X ^ 9 + X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1
    let h : (ZMod 2)[X] := X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + 1
    let f : Fin 2 → (ZMod 2)[X] := fun s ↦ if s.1 = 0 then X else X ^ 4 + 1
    g * h = X ^ 15 - 1 ∧ 2 ≤ 15 - g.natDegree ∧
      StrictMono (fun s : Fin 2 ↦ (f s).natDegree) ∧
      (∀ s : Fin 2, (f s).natDegree < h.natDegree) ∧
      (∀ s : Fin 2, IsCoprime (f s) h) ∧ IsCoprime (f 0) (f 1) ∧
      (TauCeti.cyclicCodeOfGenPoly 15 g : Set (Fin 15 → ZMod 2)).hammingMinDist = 6 ∧
      subBlockMinDist (oneGenTypeIIQuasiCyclicCode 2 15 g f) 2 ≤ 8 ∧
      subBlockMinDist (oneGenTypeIIQuasiCyclicCode 2 15 g f) 2 <
        TauCeti.griesmerBound (Fintype.card (ZMod 2)) 2
          (TauCeti.cyclicCodeOfGenPoly 15 g : Set (Fin 15 → ZMod 2)).hammingMinDist := by
  intro g h f
  have htwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  have hgh : g * h = X ^ 15 - 1 := by
    dsimp only [g, h]
    linear_combination (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + 2 * X ^ 9 + 2 * X ^ 8 +
      X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + 1) * htwo
  have hg_deg : g.natDegree = 9 := by dsimp [g]; compute_degree!
  have hh_deg : h.natDegree = 6 := by dsimp [h]; compute_degree!
  have hf0_deg : (f 0).natDegree = 1 := by dsimp [f]; compute_degree!
  have hf1_deg : (f 1).natDegree = 4 := by dsimp [f]; compute_degree!
  have hf_mono : StrictMono (fun s : Fin 2 ↦ (f s).natDegree) := fun s₁ s₂ hs ↦ by
    fin_cases s₁ <;> fin_cases s₂ <;> simp_all
  have hf_lt_h : ∀ s : Fin 2, (f s).natDegree < h.natDegree := fun s ↦ by
    fin_cases s <;> simp [hf0_deg, hf1_deg, hh_deg]
  have hcop0 : IsCoprime (f 0) h := ⟨X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2, 1, by
    dsimp only [f, h]; simp only [Fin.val_zero, ite_true]
    linear_combination (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3) * htwo⟩
  have hcop1 : IsCoprime (f 1) h := by
    have hcop_lin : IsCoprime (X + 1 : (ZMod 2)[X]) h := ⟨-(X ^ 5 + X ^ 3), 1, by dsimp [h]; ring⟩
    rw [show f 1 = (X + 1) ^ 4 by dsimp only [f]; simp only [Fin.val_one, one_ne_zero, ite_false]
                                  linear_combination -(2 * X ^ 3 + 3 * X ^ 2 + 2 * X) * htwo]
    exact hcop_lin.pow_left
  have hcop_all : ∀ s : Fin 2, IsCoprime (f s) h := fun s ↦ by
    fin_cases s <;> [exact hcop0; exact hcop1]
  have hcop_f : IsCoprime (f 0) (f 1) := ⟨X ^ 3, 1, by
    dsimp only [f]; simp only [Fin.val_zero, ite_true, Fin.val_one, one_ne_zero, ite_false]
    linear_combination X ^ 4 * htwo⟩
  have hd_base : (TauCeti.cyclicCodeOfGenPoly 15 g : Set (Fin 15 → ZMod 2)).hammingMinDist = 6 :=
    counterexample_thm9_base_dist
  have hd2_le : subBlockMinDist (oneGenTypeIIQuasiCyclicCode 2 15 g f) 2 ≤ 8 := by
    let p₀ : (ZMod 2)[X] := X ^ 12 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X
    let M : (ZMod 2)[X] := X ^ 15 - 1
    have hM0 : M ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one dvd_rfl
    have hp₀_deg : p₀.degree < M.degree := by
      rw [show M.degree = ((15 : ℕ) : WithBot ℕ) by
        simpa only [M, C_1] using Polynomial.degree_X_pow_sub_C (by decide : 0 < 15) (1 : ZMod 2)]
      exact Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (by dsimp [p₀]; compute_degree!))
    let a₀ : (ZMod 2)[X] := X ^ 2 + X + 1
    have hmod0 : (a₀ * f 0 * g) % M = p₀ := poly_mod_eq_of_dvd_sub hM0 ⟨0, by
      dsimp only [a₀, f, g, p₀]; simp only [Fin.val_zero, ite_true, mul_zero]
      linear_combination (X ^ 11 + X ^ 10 + X ^ 7 + X ^ 6 + X ^ 5) * htwo⟩ hp₀_deg
    have hmod1 : (a₀ * f 1 * g) % M = p₀ := poly_mod_eq_of_dvd_sub hM0 ⟨1, by
      dsimp only [a₀, f, g, p₀, M]; simp only [Fin.val_one, one_ne_zero, ite_false, mul_one]
      linear_combination (X ^ 14 + X ^ 13 + X ^ 11 + 2 * X ^ 10 + 2 * X ^ 9 + X ^ 8 + X ^ 7 +
        X ^ 6 + 2 * X ^ 5 + X ^ 4 + 1) * htwo⟩ hp₀_deg
    let T₀ : Finset (Fin 2) := Finset.univ
    let w₀ := oneGenTypeIIQuasiCyclicMap (ZMod 2) 2 15 g f a₀
    have hw₀ : w₀ ∈ oneGenTypeIIQuasiCyclicCode 2 15 g f := ⟨a₀, rfl⟩
    have hblk_eq : ∀ s : Fin 2, ∀ j : Fin 15,
        w₀ (finProdFinEquiv (s, j)) = TauCeti.polyToCodeword 15 p₀ j := fun s j ↦ by
      dsimp only [w₀]; rw [oneGenTypeIIQuasiCyclicMap_apply]
      change TauCeti.polyToCodeword 15 ((a₀ * f s * g) % M) j = _
      rcases (by fin_cases s <;> decide : s = 0 ∨ s = 1) with rfl | rfl <;> [rw [hmod0]; rw [hmod1]]
    have hle := subBlockMinDist_le_card_of_mem T₀ hw₀ (r₀ := 0) (by decide)
      (j₀ := 1) (by rw [hblk_eq, TauCeti.polyToCodeword_apply]; simp [p₀])
    rw [show T₀.card = 2 by decide] at hle
    have hset_eq : (Finset.univ.filter fun j : Fin 15 ↦
        ∃ r ∈ T₀, w₀ (finProdFinEquiv (r, j)) ≠ 0) =
        ({1, 2, 3, 4, 6, 8, 9, 12} : Finset (Fin 15)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T₀, hblk_eq,
        TauCeti.polyToCodeword_apply, exists_const]
      fin_cases j <;> simp [p₀, Polynomial.coeff_X]
    rw [hset_eq] at hle; exact hle.trans_eq (by decide)
  refine ⟨hgh, by rw [hg_deg]; decide, hf_mono, hf_lt_h, hcop_all, hcop_f, hd_base, hd2_le, ?_⟩
  rw [hd_base, ZMod.card, show TauCeti.griesmerBound 2 2 6 = 9 by
    rw [TauCeti.griesmerBound_def]; decide]; omega

end OneGenQuasiCyclicTypeII

end Papers.arxiv_2511_15207
