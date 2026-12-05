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

public import Papers.arxiv_2510_04921.CountingBounds
import Mathlib.Tactic.Linarith

/-!
# Commutative-Depth Lower Bound for Linear (CNOT) Operations

This module formalizes Theorem `thm:lower_bound_linear` of Section 4.3 of Cleve–Ding–Schaeffer
(`arXiv:2510.04921`): on sufficiently many bits (all `n ≥ 14`), there exist invertible linear
operations requiring CNOT commutative depth at least `4` (even up to global phase).
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### Part 1: CNOT commutation and Theorem (`thm:lower_bound_linear`) -/

/-- Elementary transvection `1 + E_{t, c}` in `GL(n, 𝔽₂)` for `t ≠ c`. -/
private def cnotTransvGL {n : ℕ} (t c : Fin n) (h : t ≠ c) : GL (Fin n) (ZMod 2) where
  val := 1 + Matrix.single t c 1
  inv := 1 + Matrix.single t c 1
  val_inv := by
    rw [mul_add, add_mul, add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, add_assoc]
    have hsq : Matrix.single t c (1 : ZMod 2) * Matrix.single t c 1 = 0 := by
      ext r s
      rw [Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero; intro k _
      by_cases h1 : t = r ∧ c = k
      · rcases h1 with ⟨rfl, rfl⟩
        have hne : ¬(t = c ∧ c = s) := fun hc => h hc.1
        simp [hne]
      · simp [Matrix.single_apply, h1]
    rw [hsq, add_zero]
    ext r s
    simp only [Matrix.add_apply, Matrix.one_apply, ← add_assoc]
    have h2 : Matrix.single t c (1 : ZMod 2) r s + Matrix.single t c 1 r s = 0 :=
      CharTwo.add_self_eq_zero _
    rw [add_assoc, h2, add_zero]
  inv_val := by
    rw [mul_add, add_mul, add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, add_assoc]
    have hsq : Matrix.single t c (1 : ZMod 2) * Matrix.single t c 1 = 0 := by
      ext r s
      rw [Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero; intro k _
      by_cases h1 : t = r ∧ c = k
      · rcases h1 with ⟨rfl, rfl⟩
        have hne : ¬(t = c ∧ c = s) := fun hc => h hc.1
        simp [hne]
      · simp [Matrix.single_apply, h1]
    rw [hsq, add_zero]
    ext r s
    simp only [Matrix.add_apply, Matrix.one_apply, ← add_assoc]
    have h2 : Matrix.single t c (1 : ZMod 2) r s + Matrix.single t c 1 r s = 0 :=
      CharTwo.add_self_eq_zero _
    rw [add_assoc, h2, add_zero]

private theorem cnotPlaced_matrix_eq_cnotTransvGL {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (cnotPlaced c t h).matrix = linearPermUnitary (cnotTransvGL t c h.symm) := by
  apply Subtype.ext; ext y x
  rw [cnotPlaced_matrix_apply, linearPermUnitary_apply]
  have hact : applyBinMat (cnotTransvGL t c h.symm).val x = Function.update x t (x t ^^ x c) := by
    funext i; apply boolToZMod2.injective
    rw [applyBinMat_apply]
    change ((1 + Matrix.single t c (1 : ZMod 2)) *ᵥ vecToZMod2 n x) i = _
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Matrix.mulVec, dotProduct]
    by_cases hit : i = t
    · subst hit
      rw [Finset.sum_eq_single c]
      · simp only [Matrix.single_apply, true_and, ↓reduceIte, one_mul, Function.update_self,
          vecToZMod2_apply]
        exact (boolToZMod2_xor (x i) (x c)).symm
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [Finset.sum_eq_zero (fun k _ => by simp [Ne.symm hit]), add_zero,
        Function.update_of_ne hit, vecToZMod2_apply]
  rw [hact]

/-- Any placed 2-qubit CNOT gate matches `cnotPlaced` on its two wires. -/
private theorem placedGate_cnot_eq {n : ℕ} (wires : Fin 2 ↪ Fin n) :
    (PlacedGate.mk 2 Gate.cnot wires).matrix =
      (cnotPlaced (wires 0) (wires 1)
        (fun h => by have := wires.injective h; simp at this)).matrix := by
  have hne : wires 0 ≠ wires 1 := fun h => by have := wires.injective h; simp at this
  apply Subtype.ext; ext y x
  rw [PlacedGate.matrix_apply, cnotPlaced_matrix_apply, Gate.cnot_apply]
  have hiff : ((∀ j, (¬∃ i : Fin 2, wires i = j) → y j = x j) ∧
      y ∘ wires = Function.update (x ∘ wires) 1 ((x ∘ wires) 1 ^^ (x ∘ wires) 0)) ↔
      y = Function.update x (wires 1) (x (wires 1) ^^ x (wires 0)) := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hj1 : j = wires 1
      · subst hj1; simpa using congrFun hon 1
      · by_cases hj0 : j = wires 0
        · subst hj0; simpa [Function.update_of_ne hne] using congrFun hon 0
        · rw [Function.update_of_ne hj1]
          apply hoff; rintro ⟨i, rfl⟩; fin_cases i <;> simp_all
    · intro hy; subst hy
      refine ⟨fun j hj => Function.update_of_ne (fun h => hj ⟨1, h.symm⟩) _ _, ?_⟩
      funext i; fin_cases i
      · simp
      · simp
  by_cases h1 : ∀ j, (¬∃ i : Fin 2, wires i = j) → y j = x j
  · rw [ite_eq_left h1]
    by_cases h2 : y ∘ wires = Function.update (x ∘ wires) 1 ((x ∘ wires) 1 ^^ (x ∘ wires) 0)
    · rw [ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hiff.mpr h).2)]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mpr h).1)]

/-- Two CNOT gates commute only if neither control equals the other's target. -/
private theorem cnotPlaced_commute_imp {n : ℕ} {c₁ t₁ c₂ t₂ : Fin n}
    (h₁ : c₁ ≠ t₁) (h₂ : c₂ ≠ t₂)
    (hcomm : Commute (cnotPlaced c₁ t₁ h₁).matrix (cnotPlaced c₂ t₂ h₂).matrix) :
    c₁ ≠ t₂ ∧ c₂ ≠ t₁ := by
  have hgl : cnotTransvGL t₁ c₁ h₁.symm * cnotTransvGL t₂ c₂ h₂.symm =
      cnotTransvGL t₂ c₂ h₂.symm * cnotTransvGL t₁ c₁ h₁.symm := by
    apply linearPermUnitary_injective n
    rw [linearPermUnitary_mul, linearPermUnitary_mul, ← cnotPlaced_matrix_eq_cnotTransvGL,
      ← cnotPlaced_matrix_eq_cnotTransvGL]
    exact hcomm.eq
  have hmat := congrArg Units.val hgl
  have hsingle : ∀ (a b c d : Fin n),
      (Matrix.single a b (1 : ZMod 2) * Matrix.single c d 1) =
        if b = c then Matrix.single a d 1 else 0 := by
    intro a b c d; ext r s
    rw [Matrix.mul_apply]
    by_cases hbc : b = c
    · subst hbc
      rw [ite_eq_left rfl, Finset.sum_eq_single b]
      · by_cases hr : a = r <;> by_cases hs : d = s <;> simp [hr, hs]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right hbc, Matrix.zero_apply]
      apply Finset.sum_eq_zero; intro k _
      by_cases hkb : b = k
      · subst hkb; simp [Ne.symm hbc]
      · simp [hkb]
  have hcancel : (if c₁ = t₂ then Matrix.single t₁ c₂ (1 : ZMod 2) else 0) =
      (if c₂ = t₁ then Matrix.single t₂ c₁ 1 else 0) := by
    simp only [Units.val_mul, cnotTransvGL, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
      hsingle] at hmat
    ext r s
    have h := congrFun (congrFun hmat r) s
    simp only [Matrix.add_apply] at h
    linear_combination h
  constructor
  · intro heq
    rw [ite_eq_left heq] at hcancel
    by_cases heq2 : c₂ = t₁
    · rw [ite_eq_left heq2] at hcancel
      have h0 := congrFun (congrFun hcancel t₁) t₁
      simp [heq2, h₁] at h0
    · rw [ite_eq_right heq2] at hcancel
      have h0 := congrFun (congrFun hcancel t₁) c₂
      simp at h0
  · intro heq
    rw [ite_eq_left heq] at hcancel
    by_cases heq1 : c₁ = t₂
    · rw [ite_eq_left heq1] at hcancel
      have h0 := congrFun (congrFun hcancel t₁) t₁
      simp [heq, h₁] at h0
    · rw [ite_eq_right heq1] at hcancel
      have h0 := congrFun (congrFun hcancel t₂) c₁
      simp at h0

/-- Unipotent bipartite linear map `I + M` with controls in `C` and targets in `Cᶜ`. -/
private def bipartiteMat {n : ℕ} (C : Finset (Fin n))
    (X : {t : Fin n // t ∉ C} → {c : Fin n // c ∈ C} → ZMod 2) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  1 + Matrix.of fun i j =>
    if hi : i ∉ C then if hj : j ∈ C then X ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

private theorem bipartiteMat_mul {n : ℕ} (C : Finset (Fin n))
    (X Y : {t : Fin n // t ∉ C} → {c : Fin n // c ∈ C} → ZMod 2) :
    bipartiteMat C X * bipartiteMat C Y = bipartiteMat C (X + Y) := by
  have hcross : (Matrix.of fun i j =>
      if hi : i ∉ C then if hj : j ∈ C then X ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0) *
      (Matrix.of fun i j =>
        if hi : i ∉ C then if hj : j ∈ C then Y ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0) = 0 := by
    ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro k _
    by_cases hk : k ∈ C <;> simp [hk]
  simp only [bipartiteMat, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hcross, add_zero,
    add_assoc]
  congr 1
  ext i j
  by_cases hi : i ∈ C
  · simp [hi]
  · by_cases hj : j ∈ C <;> simp [hi, hj]

private def bipartiteGL {n : ℕ} (C : Finset (Fin n))
    (X : {t : Fin n // t ∉ C} → {c : Fin n // c ∈ C} → ZMod 2) : GL (Fin n) (ZMod 2) where
  val := bipartiteMat C X
  inv := bipartiteMat C X
  val_inv := by
    rw [bipartiteMat_mul]
    have h0 : X + X = 0 := by funext t c; exact CharTwo.add_self_eq_zero _
    rw [h0]
    ext i j; simp [bipartiteMat]
  inv_val := by
    rw [bipartiteMat_mul]
    have h0 : X + X = 0 := by funext t c; exact CharTwo.add_self_eq_zero _
    rw [h0]
    ext i j; simp [bipartiteMat]

private theorem bipartiteGL_mul {n : ℕ} (C : Finset (Fin n))
    (X Y : {t : Fin n // t ∉ C} → {c : Fin n // c ∈ C} → ZMod 2) :
    bipartiteGL C X * bipartiteGL C Y = bipartiteGL C (X + Y) :=
  Units.ext (bipartiteMat_mul C X Y)

private theorem upToPhase_linearPermUnitary_iff {n : ℕ} (A B : GL (Fin n) (ZMod 2)) :
    UpToPhase (linearPermUnitary A) (linearPermUnitary B) ↔ A = B := by
  constructor
  · intro h
    rcases upToPhase_iff.mp h with ⟨c, _, hAB⟩
    apply linearPermUnitary_injective n
    apply Subtype.ext
    have h1 : ∀ x : Fin n → Bool, applyBinMat A.val x = applyBinMat B.val x := by
      intro x
      have h0 := congrFun (congrFun hAB (applyBinMat A.val x)) x
      simp only [linearPermUnitary_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceIte] at h0
      by_contra hne
      rw [ite_eq_right hne, mul_zero] at h0
      exact one_ne_zero h0
    ext y x
    rw [linearPermUnitary_apply, linearPermUnitary_apply, h1 x]
  · intro h; subst h; exact UpToPhase.refl _

/-- Every commuting CNOT layer realizes a bipartite unipotent transformation `bipartiteGL C X`. -/
private theorem cnotLayer_eq_bipartiteGL {n : ℕ} {L : Circuit n}
    (hL : IsCommutingLayer cnotGateSet L) :
    ∃ (C : Finset (Fin n)) (X : {t : Fin n // t ∉ C} → {c : Fin n // c ∈ C} → ZMod 2),
      L.matrix = linearPermUnitary (bipartiteGL C X) := by
  classical
  let isCtrl : Fin n → Prop := fun c =>
    ∃ g ∈ L, ∃ h : g.arity = 2, g.wires (Fin.cast h.symm 0) = c
  let C : Finset (Fin n) := Finset.univ.filter isCtrl
  have hgate : ∀ g ∈ L, ∃ (c t : Fin n) (h : c ≠ t),
      c ∈ C ∧ t ∉ C ∧ g.matrix = linearPermUnitary (cnotTransvGL t c h.symm) := by
    intro g hg
    have hmem : (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩ :=
      (mem_cnotGateSet_iff _).mp (hL.isOver g hg)
    cases g with
    | mk arity gate wires =>
      simp only [Sigma.mk.inj_iff] at hmem
      rcases hmem with ⟨rfl, hgate_eq⟩
      have hgate' : gate = Gate.cnot := eq_of_heq hgate_eq
      subst hgate'
      have hne : wires 0 ≠ wires 1 := fun h => by
        have := wires.injective h; simp at this
      have hg_eq : (PlacedGate.mk 2 Gate.cnot wires).matrix =
          (cnotPlaced (wires 0) (wires 1) hne).matrix :=
        placedGate_cnot_eq wires
      refine ⟨wires 0, wires 1, hne, ?_, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hg, rfl, rfl⟩
      · intro htC
        rcases (Finset.mem_filter.mp htC).2 with ⟨g₂, hg₂, har2, hc2⟩
        have hmem2 := (mem_cnotGateSet_iff _).mp (hL.isOver g₂ hg₂)
        cases g₂ with
        | mk ar₂ gate₂ wires₂ =>
          simp only [Sigma.mk.inj_iff] at hmem2
          rcases hmem2 with ⟨rfl, hgate2_eq⟩
          have hgate2' : gate₂ = Gate.cnot := eq_of_heq hgate2_eq
          subst hgate2'
          have hne2 : wires₂ 0 ≠ wires₂ 1 := fun h => by
            have := wires₂.injective h; simp at this
          have hcomm := hL.commute _ hg _ hg₂
          have hg2_eq : (PlacedGate.mk 2 Gate.cnot wires₂).matrix =
              (cnotPlaced (wires₂ 0) (wires₂ 1) hne2).matrix :=
            placedGate_cnot_eq wires₂
          rw [hg_eq, hg2_eq] at hcomm
          have hcontra := (cnotPlaced_commute_imp hne hne2 hcomm).2
          exact hcontra hc2
      · rw [hg_eq, cnotPlaced_matrix_eq_cnotTransvGL]
  have haux : ∀ L' : Circuit n, (∀ g ∈ L', g ∈ L) →
      ∃ X : {t : Fin n // t ∉ C} → {c : Fin n // c ∈ C} → ZMod 2,
        L'.matrix = linearPermUnitary (bipartiteGL C X) := by
    intro L' hsub
    induction L' with
    | nil =>
      refine ⟨0, ?_⟩
      have hb0 : bipartiteGL C 0 = 1 := by
        apply Units.ext; ext i j; simp [bipartiteGL, bipartiteMat]
      rw [hb0, linearPermUnitary_one]; simp
    | cons g gs ih =>
      rcases ih (fun g' hg' => hsub g' (List.mem_cons_of_mem g hg')) with ⟨Xgs, hXgs⟩
      rcases hgate g (hsub g List.mem_cons_self) with ⟨c, t, hct, hcC, htC, hgmat⟩
      let Xg : {t : Fin n // t ∉ C} → {c : Fin n // c ∈ C} → ZMod 2 :=
        fun t' c' => if t = t'.1 ∧ c = c'.1 then 1 else 0
      have hXg : cnotTransvGL t c hct.symm = bipartiteGL C Xg := by
        apply Units.ext; ext i j
        simp only [cnotTransvGL, bipartiteGL, bipartiteMat, Matrix.add_apply, Matrix.one_apply,
          Matrix.single_apply, Matrix.of_apply, Xg]
        congr 1
        by_cases hi : i ∉ C
        · by_cases hj : j ∈ C
          · simp [hi, hj]
          · have : ¬(t = i ∧ c = j) := fun h => hj (h.2 ▸ hcC)
            simp [hi, hj, this]
        · have : ¬(t = i ∧ c = j) := fun h => hi (h.1 ▸ htC)
          simp [hi, this]
      refine ⟨Xgs + Xg, ?_⟩
      rw [Circuit.matrix_cons, hXgs, hgmat, hXg, ← linearPermUnitary_mul, bipartiteGL_mul]
  rcases haux L (fun _ h => h) with ⟨X, hX⟩
  exact ⟨C, X, hX⟩

/-- Explicit threshold version of Theorem (`thm:lower_bound_linear`): for every `n ≥ 14`, there
exists an invertible linear transformation `M ∈ GL(n, 𝔽₂)` whose CNOT commutative depth (even up
to global phase) is at least `4`. -/
theorem thm_lower_bound_linear_explicit {n : ℕ} (hn : 14 ≤ n) :
    ∃ M : GL (Fin n) (ZMod 2),
      ∀ C : LayeredCircuit cnotGateSet n,
        UpToPhase C.matrix (linearPermUnitary M) → 4 ≤ C.depth := by
  classical
  let LayerCode := Σ C : Finset (Fin n), ({t : Fin n // t ∉ C} → {c : Fin n // c ∈ C} → ZMod 2)
  have hcard_layer : Fintype.card LayerCode ≤ 2 ^ (n + n * n / 4) := by
    rw [Fintype.card_sigma]
    have hterm : ∀ C : Finset (Fin n),
        Fintype.card ({t : Fin n // t ∉ C} → {c : Fin n // c ∈ C} → ZMod 2) ≤
          2 ^ (n * n / 4) := by
      intro C
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_mul]
      refine Nat.pow_le_pow_right (by decide) ?_
      have h1 : Fintype.card {c : Fin n // c ∈ C} = C.card := Fintype.card_coe C
      have h2 : Fintype.card {t : Fin n // t ∉ C} = n - C.card := by
        have htot := Fintype.card_subtype_compl (fun x : Fin n => x ∈ C)
        rw [Fintype.card_fin, h1] at htot
        omega
      rw [h1, h2]
      have hle : C.card ≤ n := by simpa using C.card_le_univ
      have h4 : 4 * (C.card * (n - C.card)) ≤ n * n := by
        zify [hle]; nlinarith [sq_nonneg ((n : ℤ) - 2 * C.card)]
      omega
    calc ∑ C : Finset (Fin n),
            Fintype.card ({t : Fin n // t ∉ C} → {c : Fin n // c ∈ C} → ZMod 2)
        ≤ ∑ _C : Finset (Fin n), 2 ^ (n * n / 4) := Finset.sum_le_sum fun C _ => hterm C
      _ = 2 ^ n * 2 ^ (n * n / 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            smul_eq_mul]
      _ = 2 ^ (n + n * n / 4) := (pow_add 2 n (n * n / 4)).symm
  let evalLayer : LayerCode → GL (Fin n) (ZMod 2) := fun ⟨C, X⟩ => bipartiteGL C X
  let evalSeq : (Σ d : Fin 4, Fin d.val → LayerCode) → GL (Fin n) (ZMod 2) := fun ⟨d, f⟩ =>
    (List.ofFn (fun i : Fin d.val => evalLayer (f i))).reverse.prod
  have hcard_dom : Fintype.card (Σ d : Fin 4, Fin d.val → LayerCode) <
      Fintype.card (GL (Fin n) (ZMod 2)) := by
    have hdom_le : Fintype.card (Σ d : Fin 4, Fin d.val → LayerCode) ≤
        4 * (2 ^ (n + n * n / 4)) ^ 3 := by
      rw [Fintype.card_sigma]
      have h1 : ∀ d : Fin 4,
          Fintype.card (Fin d.val → LayerCode) ≤ (2 ^ (n + n * n / 4)) ^ 3 := by
        intro d
        rw [Fintype.card_fun, Fintype.card_fin]
        calc (Fintype.card LayerCode) ^ d.val
            ≤ (2 ^ (n + n * n / 4)) ^ d.val := Nat.pow_le_pow_left hcard_layer d.val
          _ ≤ (2 ^ (n + n * n / 4)) ^ 3 :=
              Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by decide)) (by omega)
      calc ∑ d : Fin 4, Fintype.card (Fin d.val → LayerCode)
          ≤ ∑ _d : Fin 4, (2 ^ (n + n * n / 4)) ^ 3 := Finset.sum_le_sum fun d _ => h1 d
        _ = 4 * (2 ^ (n + n * n / 4)) ^ 3 := by simp
    have hgl := card_GL_zmod2_lower (show 1 ≤ n by omega)
    have hexp : 16 * (2 ^ (n + n * n / 4)) ^ 3 ≤ 2 ^ (n * n) := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_add]
      refine Nat.pow_le_pow_right (by decide) ?_
      have hdiv : 4 * (n * n / 4) ≤ n * n := Nat.mul_div_le (n * n) 4
      have hquad : 16 + 12 * n ≤ n * n := by nlinarith
      omega
    have h4 : 4 * Fintype.card (Σ d : Fin 4, Fin d.val → LayerCode) ≤ 2 ^ (n * n) := by
      calc 4 * Fintype.card (Σ d : Fin 4, Fin d.val → LayerCode)
          ≤ 4 * (4 * (2 ^ (n + n * n / 4)) ^ 3) := Nat.mul_le_mul_left 4 hdom_le
        _ = 16 * (2 ^ (n + n * n / 4)) ^ 3 := by ring
        _ ≤ 2 ^ (n * n) := hexp
    omega
  have himg_lt : (Finset.univ.image evalSeq).card <
      (Finset.univ : Finset (GL (Fin n) (ZMod 2))).card :=
    lt_of_le_of_lt Finset.card_image_le (by simpa using hcard_dom)
  rcases Finset.exists_mem_notMem_of_card_lt_card himg_lt with ⟨M, _, hMnot⟩
  refine ⟨M, ?_⟩
  intro C hCM
  by_contra hlt
  push Not at hlt
  rw [LayeredCircuit.depth_eq_layers_length] at hlt
  have hcode : ∀ i : Fin C.layers.length,
      ∃ lc : LayerCode, (C.layers.get i).matrix = linearPermUnitary (evalLayer lc) := by
    intro i
    rcases cnotLayer_eq_bipartiteGL (C.isCommuting _ (List.get_mem _ i)) with ⟨Cset, X, hX⟩
    exact ⟨⟨Cset, X⟩, hX⟩
  choose f hf using hcode
  have hprod_mat : ∀ (Ls : List (Circuit n)) (gs : List (GL (Fin n) (ZMod 2))),
      Ls.length = gs.length →
      (∀ (k : ℕ) (h1 : k < Ls.length) (h2 : k < gs.length),
        (Ls[k]'h1).matrix = linearPermUnitary (gs[k]'h2)) →
      Circuit.matrix Ls.flatten = linearPermUnitary gs.reverse.prod := by
    intro Ls
    induction Ls with
    | nil =>
      intro gs hlen _
      cases gs with
      | nil => simp [linearPermUnitary_one]
      | cons _ _ => simp at hlen
    | cons L Ls ih =>
      intro gs hlen hget
      cases gs with
      | nil => simp at hlen
      | cons g gs =>
        simp only [List.flatten_cons, Circuit.matrix_append, List.reverse_cons, List.prod_append,
          List.prod_singleton, linearPermUnitary_mul]
        have h0 := hget 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at h0
        rw [ih gs (Nat.succ.inj hlen) (fun k h1 h2 => hget (k + 1) (Nat.succ_lt_succ h1)
          (Nat.succ_lt_succ h2)), h0]
  have hC_eq : C.matrix =
      linearPermUnitary (evalSeq ⟨⟨C.layers.length, hlt⟩, f⟩) := by
    rw [LayeredCircuit.matrix_eq_flatten]
    apply hprod_mat C.layers (List.ofFn fun i : Fin C.layers.length => evalLayer (f i))
    · simp
    · intro k h1 h2
      simpa using hf ⟨k, h1⟩
  rw [hC_eq, upToPhase_linearPermUnitary_iff] at hCM
  apply hMnot
  exact Finset.mem_image.mpr ⟨⟨⟨C.layers.length, hlt⟩, f⟩, Finset.mem_univ _, hCM⟩

/-- **Theorem (`thm:lower_bound_linear`)**: on sufficiently many bits, there exist invertible
linear operations requiring CNOT circuits of commutative depth `4` or higher. -/
theorem thm_lower_bound_linear :
    ∃ N : ℕ, ∀ n ≥ N, ∃ M : GL (Fin n) (ZMod 2),
      ∀ C : LayeredCircuit cnotGateSet n,
        UpToPhase C.matrix (linearPermUnitary M) → 4 ≤ C.depth :=
  ⟨14, fun _ hn => thm_lower_bound_linear_explicit hn⟩

end Papers.arxiv_2510_04921
