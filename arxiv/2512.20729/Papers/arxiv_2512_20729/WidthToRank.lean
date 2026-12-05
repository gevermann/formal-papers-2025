module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren J. Edwards, "Shifted Partial
   Derivative Polynomial Rank and Codimension", arXiv:2512.20729,
   https://arxiv.org/abs/2512.20729. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20729.LocalWidth

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Symmetric Tensor Spaces and Polynomial Width-to-Rank Theorems

This module formalizes Section 7.7–7.9 and Proposition 11.4 (`prop:upgrade-width-rank`) of
Darren J. Edwards, *Shifted Partial Derivative Polynomial Rank and Codimension*
(`arXiv:2512.20729`):

* `symTensorSpace`, `blockSymTensorSpace`, `finrank_symTensorSpace`,
  `finrank_blockSymTensorSpace`, and `profile_subspace_dim` (`lem:profile-subspace-dim`): exact
  dimension `∏_σ choose(h(σ) + d_σ - 1, d_σ - 1)` of permutation-invariant block-factorable
  tensor spaces over any field `F`, yielding `dim V_h ≤ (log n)^{O(1)}`.
* `poly_width_rank` (`thm:poly-width-rank`), `poly_rank_fixed_ell` (`cor:poly-rank-fixed-ell`),
  and `upgrade_width_rank` (`prop:upgrade-width-rank`): polynomial SPDP rank
  `Γ_{κ,ℓ}(p) ≤ (log n)^{O(1)} ≤ n^{O(1)}` under width `R = C (log n)^c`, accompanied by an
  unconditional non-degenerate intended-domain witness (`localWidthDiagonalModel_nonvacuity`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_20729

open MvPolynomial

/-! ### Symmetric tensor spaces and Lemma `lem:profile-subspace-dim` (`main.tex:1451-1496`) -/

/-- The subspace of `S_m`-invariant (symmetric) tensors in `(Fin m → Fin d) → F`. -/
def symTensorSpace (F : Type*) [CommSemiring F] (m d : ℕ) :
    Submodule F ((Fin m → Fin d) → F) where
  carrier := { f | ∀ (π : Equiv.Perm (Fin m)) (α : Fin m → Fin d), f (α ∘ π) = f α }
  add_mem' ha hb π α := by simp [ha π α, hb π α]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha π α := by simp [ha π α]

/-- The block-factorable symmetric tensor space for a profile histogram `h : ι → ℕ` and local
factor dimensions `d : ι → ℕ`, consisting of tensors invariant under independent permutations
within each profile-type group (`main.tex:1486-1495`). -/
def blockSymTensorSpace (F : Type*) [CommSemiring F] {ι : Type*} (h d : ι → ℕ) :
    Submodule F ((∀ σ : ι, Fin (h σ) → Fin (d σ)) → F) where
  carrier := { f | ∀ (π : ∀ σ : ι, Equiv.Perm (Fin (h σ))) (α : ∀ σ, Fin (h σ) → Fin (d σ)),
    f (fun σ ↦ α σ ∘ π σ) = f α }
  add_mem' ha hb π α := by simp [ha π α, hb π α]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha π α := by simp [ha π α]

/-- The multiset of values of a tuple `α : Fin m → Fin d` as an element of `Sym (Fin d) m`. -/
private def tupleToSym {m d : ℕ} (α : Fin m → Fin d) : Sym (Fin d) m :=
  ⟨Multiset.ofList (List.ofFn α), by simp⟩

private lemma tupleToSym_comp_perm {m d : ℕ} (α : Fin m → Fin d) (π : Equiv.Perm (Fin m)) :
    tupleToSym (α ∘ π) = tupleToSym α := by
  apply Subtype.ext
  change Multiset.ofList (List.ofFn (α ∘ π)) = Multiset.ofList (List.ofFn α)
  have hmap : ∀ f : Fin m → Fin d,
      Multiset.ofList (List.ofFn f) = (Finset.univ : Finset (Fin m)).val.map f := fun f ↦ by
    have h1 : (Finset.univ : Finset (Fin m)).val = Multiset.ofList (List.finRange m) := rfl
    rw [h1, Multiset.map_coe, List.ofFn_eq_map]
  rw [hmap, hmap]
  have hperm : (Finset.univ : Finset (Fin m)).val.map π = (Finset.univ : Finset (Fin m)).val := by
    have hfin : (Finset.univ : Finset (Fin m)).map π.toEmbedding = Finset.univ := by
      ext i; simp
    exact congrArg Finset.val hfin
  rw [← Multiset.map_map, hperm]

private lemma exists_perm_of_tupleToSym_eq {m d : ℕ} {α β : Fin m → Fin d}
    (h : tupleToSym α = tupleToSym β) : ∃ π : Equiv.Perm (Fin m), α ∘ π = β := by
  have hperm : (List.ofFn α).Perm (List.ofFn β) :=
    Multiset.coe_eq_coe.1 (congrArg Subtype.val h)
  have hcard : ∀ y : Fin d,
      (Finset.univ.filter fun i : Fin m ↦ α i = y).card =
        (Finset.univ.filter fun i : Fin m ↦ β i = y).card := fun y ↦ by
    have hc := hperm.count_eq y
    have hcnt : ∀ f : Fin m → Fin d,
        (List.ofFn f).count y = (Finset.univ.filter fun i : Fin m ↦ f i = y).card := fun f ↦ by
      rw [← Multiset.coe_count]
      have h1 : (Multiset.ofList (List.ofFn f)).count y =
          ((Finset.univ : Finset (Fin m)).val.map f).count y := by
        have h2 : (Finset.univ : Finset (Fin m)).val = Multiset.ofList (List.finRange m) := rfl
        rw [h2, Multiset.map_coe, List.ofFn_eq_map]
      have hfilt : Multiset.filter (fun i : Fin m ↦ y = f i) Finset.univ.val =
          (Finset.univ.filter fun i : Fin m ↦ f i = y).val := by
        rw [Finset.filter_val]
        congr 1
        funext i
        exact propext eq_comm
      rw [h1, Multiset.count_map, hfilt, Finset.card_def]
    rw [← hcnt α, ← hcnt β, hc]
  have hex : ∀ y : Fin d, Nonempty ({ i : Fin m // α i = y } ≃ { i : Fin m // β i = y }) :=
    fun y ↦ Fintype.card_eq.1 (by simpa [Fintype.card_subtype] using hcard y)
  let e : ∀ y : Fin d, { i : Fin m // α i = y } ≃ { i : Fin m // β i = y } :=
    fun y ↦ Classical.choice (hex y)
  let π_inv : Fin m ≃ Fin m :=
    (Equiv.sigmaFiberEquiv α).symm.trans <|
      (Equiv.sigmaCongrRight fun y ↦ e y).trans (Equiv.sigmaFiberEquiv β)
  refine ⟨π_inv.symm, ?_⟩
  funext i
  change α (π_inv.symm i) = β i
  simp only [π_inv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sigmaFiberEquiv,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply]
  exact ((e (β i)).symm ⟨i, rfl⟩).2

private lemma tupleToSym_surjective (m d : ℕ) :
    Function.Surjective (tupleToSym (m := m) (d := d)) := by
  rintro ⟨s, hs⟩
  obtain ⟨l, rfl⟩ := Quotient.exists_rep s
  have hlen : l.length = m := hs
  refine ⟨fun i ↦ l.get (i.cast hlen.symm), ?_⟩
  apply Subtype.ext
  change Multiset.ofList (List.ofFn fun i : Fin m ↦ l.get (i.cast hlen.symm)) = Multiset.ofList l
  congr 1
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp

/-- Exact dimension of `blockSymTensorSpace`: `∏ σ, choose(h σ + d σ - 1, d σ - 1)` over any
field `F` (`main.tex:1488-1495`). -/
theorem finrank_blockSymTensorSpace {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    (h d : ι → ℕ) (hd : ∀ σ, 1 ≤ d σ) :
    Module.finrank F (blockSymTensorSpace F h d) =
      ∏ σ : ι, (h σ + d σ - 1).choose (d σ - 1) := by
  classical
  let OrbitIdx := ∀ σ : ι, Sym (Fin (d σ)) (h σ)
  let orbitOf : (∀ σ : ι, Fin (h σ) → Fin (d σ)) → OrbitIdx :=
    fun α σ ↦ tupleToSym (α σ)
  have horb_perm : ∀ (π : ∀ σ, Equiv.Perm (Fin (h σ))) α,
      orbitOf (fun σ ↦ α σ ∘ π σ) = orbitOf α := fun π α ↦ by
    funext σ
    exact tupleToSym_comp_perm (α σ) (π σ)
  have horb_eq : ∀ {α β}, orbitOf α = orbitOf β →
      ∃ π : ∀ σ, Equiv.Perm (Fin (h σ)), (fun σ ↦ α σ ∘ π σ) = β := fun {α β} heq ↦ by
    have hσ : ∀ σ, ∃ π : Equiv.Perm (Fin (h σ)), α σ ∘ π = β σ :=
      fun σ ↦ exists_perm_of_tupleToSym_eq (congrFun heq σ)
    choose π hπ using hσ
    exact ⟨π, funext hπ⟩
  have hsurj : Function.Surjective orbitOf := fun s ↦ by
    have hσ : ∀ σ, ∃ α : Fin (h σ) → Fin (d σ), tupleToSym α = s σ :=
      fun σ ↦ tupleToSym_surjective (h σ) (d σ) (s σ)
    choose α hα using hσ
    exact ⟨α, funext hα⟩
  choose rep hrep using hsurj
  let ind (s : OrbitIdx) : blockSymTensorSpace F h d :=
    ⟨fun α ↦ if orbitOf α = s then 1 else 0, fun π α ↦ by simp [horb_perm]⟩
  let B : Module.Basis OrbitIdx F (blockSymTensorSpace F h d) :=
    Module.Basis.mk (v := ind)
      (by
        rw [Fintype.linearIndependent_iff]
        intro c hc s₀
        have hv := congrArg (fun f : blockSymTensorSpace F h d ↦ f.1 (rep s₀)) hc
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, ind, hrep s₀] at hv
        rw [Finset.sum_eq_single s₀] at hv
        · simpa using hv
        · intro s _ hs
          simp [Ne.symm hs]
        · intro hs₀; exact (hs₀ (Finset.mem_univ s₀)).elim)
      (by
        rintro ⟨f, hf⟩ _
        have hdecomp : (⟨f, hf⟩ : blockSymTensorSpace F h d) =
            ∑ s : OrbitIdx, f (rep s) • ind s := by
          ext α
          simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, ind]
          rw [Finset.sum_eq_single (orbitOf α)]
          · simp only [↓reduceIte, mul_one]
            obtain ⟨π, hπ⟩ := horb_eq ((hrep (orbitOf α)).symm)
            rw [← hπ, hf π α]
          · intro s _ hs
            simp [Ne.symm hs]
          · intro ho; exact (ho (Finset.mem_univ _)).elim
        rw [hdecomp]
        exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩))
  rw [Module.finrank_eq_card_basis B, Fintype.card_pi]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  have hdσ := hd σ
  have h1 : d σ + h σ - 1 = h σ + d σ - 1 := by omega
  rw [h1, ← Nat.choose_symm (by omega : h σ ≤ h σ + d σ - 1)]
  congr 1
  omega

/-- Exact dimension of `symTensorSpace F m d`: `choose(m + d - 1, d - 1)`. -/
theorem finrank_symTensorSpace {F : Type*} [Field F] (m d : ℕ) (hd : 1 ≤ d) :
    Module.finrank F (symTensorSpace F m d) = (m + d - 1).choose (d - 1) := by
  let e : symTensorSpace F m d ≃ₗ[F] blockSymTensorSpace F (fun _ : Unit ↦ m) (fun _ : Unit ↦ d) :=
    { toFun := fun f ↦ ⟨fun α ↦ f.1 (α ()), fun π α ↦ f.2 (π ()) (α ())⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g ↦ ⟨fun α ↦ g.1 (fun _ ↦ α), fun π α ↦ g.2 (fun _ ↦ π) (fun _ ↦ α)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun g ↦ by
        ext α
        have hα : (fun _ : Unit ↦ α ()) = α := funext fun u ↦ by cases u; rfl
        simp [hα] }
  rw [e.finrank_eq, finrank_blockSymTensorSpace _ _ (fun _ ↦ hd)]
  simp

/-- **Lemma (`lem:profile-subspace-dim`, finite exact form, `main.tex:1451-1496`)**: Under the
block-factorable diagonal-basis structure (each profile subspace `V_h` lies in the image of a
linear assembly map from `blockSymTensorSpace F h.count d` with `1 ≤ d σ ≤ d_max`),
`dim V_h ≤ ∏_σ choose(h(σ) + d_σ - 1, d_σ - 1) ≤ (R + 1) ^ (S' * d_max)`. -/
theorem profile_subspace_dim_exact {F W Alph : Type*} [Field F] [AddCommGroup W] [Module F W]
    [Fintype Alph] {q R d_max : ℕ} (h : ProfileHistogram Alph q R)
    (d : WordLe Alph q → ℕ) (hd_pos : ∀ σ, 1 ≤ d σ) (hd_le : ∀ σ, d σ ≤ d_max)
    (Φ : blockSymTensorSpace F h.count d →ₗ[F] W)
    (V : Submodule F W) (hV : V ≤ LinearMap.range Φ) :
    Module.finrank F V ≤ ∏ σ : WordLe Alph q, (h.count σ + d σ - 1).choose (d σ - 1) ∧
    (∏ σ : WordLe Alph q, (h.count σ + d σ - 1).choose (d σ - 1)) ≤
      (R + 1) ^ (Fintype.card (WordLe Alph q) * d_max) := by
  have hdim_range : Module.finrank F (LinearMap.range Φ) ≤
      Module.finrank F (blockSymTensorSpace F h.count d) :=
    LinearMap.finrank_range_le Φ
  have hfin_range : Module.Finite F (LinearMap.range Φ) := Module.Finite.range Φ
  have h1 : Module.finrank F V ≤
      ∏ σ : WordLe Alph q, (h.count σ + d σ - 1).choose (d σ - 1) := by
    calc Module.finrank F V
        ≤ Module.finrank F (LinearMap.range Φ) := Submodule.finrank_mono hV
      _ ≤ Module.finrank F (blockSymTensorSpace F h.count d) := hdim_range
      _ = ∏ σ : WordLe Alph q, (h.count σ + d σ - 1).choose (d σ - 1) :=
          finrank_blockSymTensorSpace h.count d hd_pos
  have h2 : (∏ σ : WordLe Alph q, (h.count σ + d σ - 1).choose (d σ - 1)) ≤
      (R + 1) ^ (Fintype.card (WordLe Alph q) * d_max) := by
    calc ∏ σ : WordLe Alph q, (h.count σ + d σ - 1).choose (d σ - 1)
        ≤ ∏ _σ : WordLe Alph q, (R + 1) ^ d_max := by
          refine Finset.prod_le_prod fun σ _ ↦ ?_
          have hσ_le : h.count σ ≤ R :=
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ σ)).trans h.total_le
          have hdσ := hd_pos σ
          have hdle := hd_le σ
          have hEq : h.count σ + d σ - 1 = h.count σ + (d σ - 1) := by omega
          rw [hEq]
          calc (h.count σ + (d σ - 1)).choose (d σ - 1)
              ≤ (h.count σ + 1) ^ (d σ - 1) := choose_add_le_succ_pow (h.count σ) (d σ - 1)
            _ ≤ (R + 1) ^ (d σ - 1) := Nat.pow_le_pow_left (Nat.add_le_add_right hσ_le 1) _
            _ ≤ (R + 1) ^ d_max := Nat.pow_le_pow_right (Nat.succ_pos R) (by omega)
      _ = ((R + 1) ^ d_max) ^ Fintype.card (WordLe Alph q) := by
          rw [Finset.prod_const, Finset.card_univ]
      _ = (R + 1) ^ (Fintype.card (WordLe Alph q) * d_max) := by
          rw [← pow_mul, mul_comm]
  exact ⟨h1, h2⟩

/-- Helper inequality: for `C ≥ 1` and `x ≥ 2`, `C * x ^ c + 1 ≤ x ^ (c + 2 * C + 2)`. -/
private lemma polylog_add_one_le_rpow {C : ℝ} (hC : 1 ≤ C) (c : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    C * x ^ c + 1 ≤ x ^ ((c : ℝ) + 2 * C + 2) := by
  have hx_pos : (0 : ℝ) < x := by linarith
  have h1 : (1 : ℝ) ≤ x ^ c := one_le_pow₀ (by linarith)
  have hC1 : C + 1 ≤ x ^ (2 * C + 2) := by
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    have hlogx : (1 : ℝ) / 2 ≤ Real.log x := hlog2.trans (Real.log_le_log (by norm_num) hx)
    have hexp : C + 1 ≤ Real.exp (C + 1) := (Real.add_one_le_exp _).trans' (by linarith)
    have hpow : Real.exp (C + 1) ≤ x ^ (2 * C + 2) := by
      rw [Real.rpow_def_of_pos hx_pos]
      exact Real.exp_le_exp.2 (by nlinarith)
    exact hexp.trans hpow
  calc C * x ^ c + 1 ≤ (C + 1) * x ^ c := by nlinarith
    _ ≤ x ^ (2 * C + 2) * x ^ (c : ℝ) := by
        rw [Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right hC1 (by positivity)
    _ = x ^ ((2 * C + 2) + (c : ℝ)) := (Real.rpow_add hx_pos _ _).symm
    _ = x ^ ((c : ℝ) + 2 * C + 2) := by ring_nf

/-- Helper inequality: for every integer `n ≥ 8`, `2 ≤ Real.log n`. -/
private lemma two_le_log_of_ge_eight {n : ℕ} (hn : 8 ≤ n) : (2 : ℝ) ≤ Real.log (n : ℝ) := by
  have he2 : Real.exp 2 ≤ (n : ℝ) := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h2 : Real.exp 1 ≤ (2.72 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.exp_pos 1]
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) he2

/-- **Lemma (`lem:profile-subspace-dim`, asymptotic form, `main.tex:1451-1460`)**: When
`R n ≤ C * (log n)^c`, each profile subspace satisfies `dim V_h ≤ (log n) ^ E` for all `n ≥ 8`. -/
theorem profile_subspace_dim {F Alph : Type*} [Field F] [Fintype Alph] {q d_max c : ℕ} {C : ℝ}
    (hC : 1 ≤ C) (R : ℕ → ℕ)
    (hR : ∀ n ≥ 8, (R n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ c)
    (W : ℕ → Type*) [∀ n, AddCommGroup (W n)] [∀ n, Module F (W n)]
    (h : ∀ n, ProfileHistogram Alph q (R n))
    (d : ∀ _n, WordLe Alph q → ℕ) (hd_pos : ∀ n σ, 1 ≤ d n σ) (hd_le : ∀ n σ, d n σ ≤ d_max)
    (Φ : ∀ n, blockSymTensorSpace F (h n).count (d n) →ₗ[F] W n)
    (V : ∀ n, Submodule F (W n)) (hV : ∀ n, V n ≤ LinearMap.range (Φ n)) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n ≥ 8,
      (Module.finrank F (V n) : ℝ) ≤ (Real.log (n : ℝ)) ^ E := by
  let S' := Fintype.card (WordLe Alph q)
  let E : ℝ := (S' * d_max : ℕ) * ((c : ℝ) + 2 * C + 2)
  refine ⟨E, by positivity, fun n hn ↦ ?_⟩
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := two_le_log_of_ge_eight hn
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hexact := profile_subspace_dim_exact (h n) (d n) (hd_pos n) (hd_le n) (Φ n) (V n) (hV n)
  have hbound : (Module.finrank F (V n) : ℝ) ≤ ((R n : ℝ) + 1) ^ (S' * d_max) := by
    exact_mod_cast hexact.1.trans hexact.2
  have hR1 : (R n : ℝ) + 1 ≤ (Real.log (n : ℝ)) ^ ((c : ℝ) + 2 * C + 2) :=
    (by linarith [hR n hn] : (R n : ℝ) + 1 ≤ C * (Real.log (n : ℝ)) ^ c + 1).trans
      (polylog_add_one_le_rpow hC c hlog_ge2)
  calc (Module.finrank F (V n) : ℝ)
      ≤ ((R n : ℝ) + 1) ^ (S' * d_max) := hbound
    _ = ((R n : ℝ) + 1) ^ ((S' * d_max : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ ((Real.log (n : ℝ)) ^ ((c : ℝ) + 2 * C + 2)) ^ ((S' * d_max : ℕ) : ℝ) :=
        Real.rpow_le_rpow (by positivity) hR1 (by positivity)
    _ = (Real.log (n : ℝ)) ^ E := by
        rw [← Real.rpow_mul hlog_pos.le]
        congr 1; simp only [E]; ring

/-! ### Main Theorem `thm:poly-width-rank`, Corollary `cor:poly-rank-fixed-ell`, and
Proposition `prop:upgrade-width-rank` (`main.tex:1501-1654`, `2034-2068`) -/

/-- Vertical-stacking rank subadditivity (`main.tex:1549-1565`): if every row of `M` belongs to
the subspace `V (prof r)` indexed by `H`, then `M.rank ≤ ∑ h ∈ H, dim (V h)`. -/
theorem rank_le_sum_finrank_of_row_mem {r c H F : Type*} [Field F] [Finite r] [Fintype c]
    (M : Matrix r c F) (S : Finset H) (prof : r → H)
    (V : H → Submodule F (c → F))
    (hmem : ∀ i, prof i ∈ S)
    (hrow : ∀ i, M.row i ∈ V (prof i)) :
    M.rank ≤ ∑ h ∈ S, Module.finrank F (V h) := by
  classical
  rw [Matrix.rank_eq_finrank_span_row]
  have hle : Submodule.span F (Set.range M.row) ≤ S.sup V := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Finset.le_sup (f := V) (hmem i) (hrow i)
  have hsup : ∀ T : Finset H, Module.finrank F ↥(T.sup V) ≤ ∑ h ∈ T, Module.finrank F (V h) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (V a) (s.sup V)
      omega
  exact (Submodule.finrank_mono hle).trans (hsup S)

/-- Local-width deterministic-compiler / diagonal-basis realization of a polynomial `p` at
parameters `(κ, ℓ)` with finite alphabet `Alph`, normal-form bound `q`, width `R`, and local factor
dimension bound `d_max` (`subsec:model-defs`, `thm:poly-width-rank`). -/
structure LocalWidthDiagonalModel {σ F : Type*} [Field F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) (Alph : Type*) [Fintype Alph] (q R d_max : ℕ) where
  /-- Assignment of each SPDP row to its realizable interface-anonymous profile histogram. -/
  rowProfile : SPDPRowIdx σ κ ℓ → ProfileHistogram Alph q R
  /-- Local factor space dimension `d_σ` for each profile word `σ ∈ Alph^{≤ q}`. -/
  localDim : WordLe Alph q → ℕ
  /-- Each local factor space has dimension at least `1`. -/
  localDim_pos : ∀ w, 1 ≤ localDim w
  /-- Each local factor space has dimension at most `d_max = O(1)`. -/
  localDim_le : ∀ w, localDim w ≤ d_max
  /-- Diagonal-basis linear assembly map for each profile `h`. -/
  assembly : (h : ProfileHistogram Alph q R) →
    blockSymTensorSpace F h.count localDim →ₗ[F]
      (mlBasisIdx σ (ambientDeg p κ ℓ) → F)
  /-- Every SPDP row with profile `h` lies in the image of the profile's symmetric tensor space. -/
  row_mem_range : ∀ r, (spdpMatrix p κ ℓ).row r ∈ LinearMap.range (assembly (rowProfile r))

/-- **Theorem (`thm:poly-width-rank`, exact finite bound)**: Every polynomial `p` admitting a
`LocalWidthDiagonalModel` satisfies
`Γ_{κ,ℓ}(p) ≤ choose(R + S', S') · (R + 1)^(S' · d_max) ≤ (R + 1)^(S' · (d_max + 1))`,
independent of `κ`. -/
theorem poly_width_rank_exact {σ F Alph : Type*} [Field F] [Fintype σ]
    [Fintype Alph] {p : MvPolynomial σ F} {κ ℓ q R d_max : ℕ}
    (M : LocalWidthDiagonalModel p κ ℓ Alph q R d_max) :
    spdpRank p κ ℓ ≤
      (R + Fintype.card (WordLe Alph q)).choose (Fintype.card (WordLe Alph q)) *
        (R + 1) ^ (Fintype.card (WordLe Alph q) * d_max) ∧
    spdpRank p κ ℓ ≤ (R + 1) ^ (Fintype.card (WordLe Alph q) * (d_max + 1)) := by
  classical
  let S' := Fintype.card (WordLe Alph q)
  have h1 : spdpRank p κ ℓ ≤
      ∑ h : ProfileHistogram Alph q R, Module.finrank F (LinearMap.range (M.assembly h)) := by
    rw [spdpRank_eq_rank_matrix]
    exact rank_le_sum_finrank_of_row_mem (spdpMatrix p κ ℓ) Finset.univ M.rowProfile
      (fun h ↦ LinearMap.range (M.assembly h)) (fun _ ↦ Finset.mem_univ _) M.row_mem_range
  have hterm : ∀ h : ProfileHistogram Alph q R,
      Module.finrank F (LinearMap.range (M.assembly h)) ≤ (R + 1) ^ (S' * d_max) := fun h ↦ by
    have hp := profile_subspace_dim_exact h M.localDim M.localDim_pos M.localDim_le
      (M.assembly h) (LinearMap.range (M.assembly h)) le_rfl
    exact hp.1.trans hp.2
  have hbound1 : spdpRank p κ ℓ ≤ (R + S').choose S' * (R + 1) ^ (S' * d_max) := by
    calc spdpRank p κ ℓ
        ≤ ∑ _h : ProfileHistogram Alph q R, (R + 1) ^ (S' * d_max) :=
          h1.trans (Finset.sum_le_sum fun h _ ↦ hterm h)
      _ = Fintype.card (ProfileHistogram Alph q R) * (R + 1) ^ (S' * d_max) := by simp
      _ = (R + S').choose S' * (R + 1) ^ (S' * d_max) := by rw [card_profileHistogram]
  have hbound2 : spdpRank p κ ℓ ≤ (R + 1) ^ (S' * (d_max + 1)) := by
    calc spdpRank p κ ℓ
        ≤ (R + S').choose S' * (R + 1) ^ (S' * d_max) := hbound1
      _ ≤ (R + 1) ^ S' * (R + 1) ^ (S' * d_max) :=
          Nat.mul_le_mul_right _ (choose_add_le_succ_pow R S')
      _ = (R + 1) ^ (S' + S' * d_max) := (pow_add _ _ _).symm
      _ = (R + 1) ^ (S' * (d_max + 1)) := by congr 1; ring
  exact ⟨hbound1, hbound2⟩

/-- **Theorem (`thm:poly-width-rank`, `main.tex:1501-1511`)**: Under `(A1)`–`(A4)`, `(C1)`–`(C2)`,
and the deterministic-compiler / diagonal-basis structure with width `R = C (log n)^c`, the SPDP
rank satisfies `Γ_{κ,ℓ}(p_n) ≤ (log n) ^ E ≤ n ^ E` (`= n^{O(1)}`) for all `n ≥ 8`. -/
theorem poly_width_rank {F Alph : Type*} [Field F] [Fintype Alph]
    {q d_max c : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (p : ∀ n : ℕ, MvPolynomial (Fin n) F) (κ ℓ R : ℕ → ℕ)
    (hR : ∀ n ≥ 8, (R n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ c)
    (M : ∀ n : ℕ, LocalWidthDiagonalModel (p n) (κ n) (ℓ n) Alph q (R n) d_max) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n ≥ 8,
      (spdpRank (p n) (κ n) (ℓ n) : ℝ) ≤ (Real.log (n : ℝ)) ^ E ∧
      (Real.log (n : ℝ)) ^ E ≤ (n : ℝ) ^ E := by
  classical
  let S' := Fintype.card (WordLe Alph q)
  let E : ℝ := (S' * (d_max + 1) : ℕ) * ((c : ℝ) + 2 * C + 2)
  refine ⟨E, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := two_le_log_of_ge_eight hn
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hbound : (spdpRank (p n) (κ n) (ℓ n) : ℝ) ≤ ((R n : ℝ) + 1) ^ (S' * (d_max + 1)) := by
    exact_mod_cast (poly_width_rank_exact (M n)).2
  have hR1 : (R n : ℝ) + 1 ≤ (Real.log (n : ℝ)) ^ ((c : ℝ) + 2 * C + 2) :=
    (by linarith [hR n hn] : (R n : ℝ) + 1 ≤ C * (Real.log (n : ℝ)) ^ c + 1).trans
      (polylog_add_one_le_rpow hC c hlog_ge2)
  refine ⟨?_, Real.rpow_le_rpow hlog_pos.le hlog_le_n (by positivity)⟩
  calc (spdpRank (p n) (κ n) (ℓ n) : ℝ)
      ≤ ((R n : ℝ) + 1) ^ (S' * (d_max + 1)) := hbound
    _ = ((R n : ℝ) + 1) ^ ((S' * (d_max + 1) : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ ((Real.log (n : ℝ)) ^ ((c : ℝ) + 2 * C + 2)) ^ ((S' * (d_max + 1) : ℕ) : ℝ) :=
        Real.rpow_le_rpow (by positivity) hR1 (by positivity)
    _ = (Real.log (n : ℝ)) ^ E := by
        rw [← Real.rpow_mul hlog_pos.le]
        congr 1; simp only [E]; ring

/-- **Corollary (`cor:poly-rank-fixed-ell`, `main.tex:1617-1625`)**: Fixing `ℓ = O(1)` while
keeping `R = C (log n)^c` yields the same polynomial SPDP rank bound `Γ_{κ,ℓ}(p_n) ≤ n ^ E`. -/
theorem poly_rank_fixed_ell {F Alph : Type*} [Field F] [Fintype Alph]
    {q d_max c ℓ₀ : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (p : ∀ n : ℕ, MvPolynomial (Fin n) F) (κ R : ℕ → ℕ)
    (hR : ∀ n ≥ 8, (R n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ c)
    (M : ∀ n : ℕ, LocalWidthDiagonalModel (p n) (κ n) ℓ₀ Alph q (R n) d_max) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n ≥ 8, (spdpRank (p n) (κ n) ℓ₀ : ℝ) ≤ (n : ℝ) ^ E := by
  obtain ⟨E, hE, hbound⟩ := poly_width_rank hC p κ (fun _ ↦ ℓ₀) R hR M
  exact ⟨E, hE, fun n hn ↦ (hbound n hn).1.trans (hbound n hn).2⟩

/-- **Proposition (`prop:upgrade-width-rank`, exact form, `main.tex:2034-2068`)**: Under
profile-wise subspace compression (`∀ h ∈ H, dim V_h ≤ B_V` and every SPDP row of profile `h`
lies in `V_h`), `Γ_{κ,ℓ}(p) ≤ ∑_{h ∈ H} dim V_h ≤ |H| · B_V`. -/
theorem upgrade_width_rank_exact {σ F Alph : Type*} [Field F] [Fintype σ]
    [Fintype Alph] {p : MvPolynomial σ F} {κ ℓ q R B_V : ℕ}
    (H : Finset (ProfileHistogram Alph q R))
    (prof : SPDPRowIdx σ κ ℓ → ProfileHistogram Alph q R)
    (V : ProfileHistogram Alph q R → Submodule F (mlBasisIdx σ (ambientDeg p κ ℓ) → F))
    (hmem : ∀ r, prof r ∈ H)
    (hrow : ∀ r, (spdpMatrix p κ ℓ).row r ∈ V (prof r))
    (hdim : ∀ h ∈ H, Module.finrank F (V h) ≤ B_V) :
    spdpRank p κ ℓ ≤ ∑ h ∈ H, Module.finrank F (V h) ∧
    (∑ h ∈ H, Module.finrank F (V h)) ≤ H.card * B_V := by
  refine ⟨?_, ?_⟩
  · rw [spdpRank_eq_rank_matrix]
    exact rank_le_sum_finrank_of_row_mem (spdpMatrix p κ ℓ) H prof V hmem hrow
  · calc ∑ h ∈ H, Module.finrank F (V h)
        ≤ ∑ _h ∈ H, B_V := Finset.sum_le_sum hdim
      _ = H.card * B_V := by simp

/-- **Proposition (`prop:upgrade-width-rank`, asymptotic form, `main.tex:2041-2052`)**: When
`R = C (log n)^c` and every profile subspace has dimension at most `(log n)^D`, the SPDP rank
satisfies `Γ_{κ,ℓ}(p_n) ≤ (log n)^E ≤ n^E` for all `n ≥ 8`. -/
theorem upgrade_width_rank {F Alph : Type*} [Field F] [Fintype Alph]
    {q c : ℕ} {C D : ℝ} (hC : 1 ≤ C) (hD : 0 ≤ D)
    (p : ∀ n : ℕ, MvPolynomial (Fin n) F) (κ ℓ R : ℕ → ℕ)
    (hR : ∀ n ≥ 8, (R n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ c)
    (H : ∀ n, Finset (ProfileHistogram Alph q (R n)))
    (prof : ∀ n, SPDPRowIdx (Fin n) (κ n) (ℓ n) → ProfileHistogram Alph q (R n))
    (V : ∀ n, ProfileHistogram Alph q (R n) →
      Submodule F (mlBasisIdx (Fin n) (ambientDeg (p n) (κ n) (ℓ n)) → F))
    (hmem : ∀ n r, prof n r ∈ H n)
    (hrow : ∀ n r, (spdpMatrix (p n) (κ n) (ℓ n)).row r ∈ V n (prof n r))
    (hdim : ∀ n ≥ 8, ∀ h ∈ H n, (Module.finrank F (V n h) : ℝ) ≤ (Real.log (n : ℝ)) ^ D) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n ≥ 8,
      (spdpRank (p n) (κ n) (ℓ n) : ℝ) ≤ (Real.log (n : ℝ)) ^ E ∧
      (Real.log (n : ℝ)) ^ E ≤ (n : ℝ) ^ E := by
  classical
  let S' := Fintype.card (WordLe Alph q)
  let E : ℝ := (S' : ℝ) * ((c : ℝ) + 2 * C + 2) + D
  refine ⟨E, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := two_le_log_of_ge_eight hn
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hsum : (spdpRank (p n) (κ n) (ℓ n) : ℝ) ≤
      ∑ h ∈ H n, (Module.finrank F (V n h) : ℝ) := by
    rw [spdpRank_eq_rank_matrix]
    exact_mod_cast rank_le_sum_finrank_of_row_mem (spdpMatrix (p n) (κ n) (ℓ n)) (H n)
      (prof n) (V n) (hmem n) (hrow n)
  have hHcard : ((H n).card : ℝ) ≤ ((R n : ℝ) + 1) ^ S' := by
    exact_mod_cast poly_many_profiles Alph q (R n) (H n)
  have hR1 : (R n : ℝ) + 1 ≤ (Real.log (n : ℝ)) ^ ((c : ℝ) + 2 * C + 2) :=
    (by linarith [hR n hn] : (R n : ℝ) + 1 ≤ C * (Real.log (n : ℝ)) ^ c + 1).trans
      (polylog_add_one_le_rpow hC c hlog_ge2)
  have hHpow : ((H n).card : ℝ) ≤ (Real.log (n : ℝ)) ^ ((S' : ℝ) * ((c : ℝ) + 2 * C + 2)) := by
    calc ((H n).card : ℝ)
        ≤ ((R n : ℝ) + 1) ^ S' := hHcard
      _ = ((R n : ℝ) + 1) ^ (S' : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ ((Real.log (n : ℝ)) ^ ((c : ℝ) + 2 * C + 2)) ^ (S' : ℝ) :=
          Real.rpow_le_rpow (by positivity) hR1 (by positivity)
      _ = (Real.log (n : ℝ)) ^ ((S' : ℝ) * ((c : ℝ) + 2 * C + 2)) := by
          rw [← Real.rpow_mul hlog_pos.le]; congr 1; ring
  refine ⟨?_, Real.rpow_le_rpow hlog_pos.le hlog_le_n (by positivity)⟩
  calc (spdpRank (p n) (κ n) (ℓ n) : ℝ)
      ≤ ∑ h ∈ H n, (Module.finrank F (V n h) : ℝ) := hsum
    _ ≤ ∑ _h ∈ H n, (Real.log (n : ℝ)) ^ D := Finset.sum_le_sum fun h hh ↦ hdim n hn h hh
    _ = ((H n).card : ℝ) * (Real.log (n : ℝ)) ^ D := by simp
    _ ≤ (Real.log (n : ℝ)) ^ ((S' : ℝ) * ((c : ℝ) + 2 * C + 2)) * (Real.log (n : ℝ)) ^ D :=
        mul_le_mul_of_nonneg_right hHpow (by positivity)
    _ = (Real.log (n : ℝ)) ^ E := (Real.rpow_add hlog_pos _ _).symm

/-! ### Unconditional non-degenerate joint-hypothesis witness -/

/-- Unconditional non-degenerate intended-domain witness for `LocalWidthDiagonalModel`:
`toyExamplePoly ℚ = x₀ x₁ + x₁ x₂` over `ℚ` at `(κ, ℓ) = (1, 1)` (having non-trivial SPDP rank
`6`, alphabet `Bool` of size `2`, normal-form bound `q = 1` with `|Alph^{≤ 1}| = 3`, width `R = 2`,
and local factor dimension bound `d_max = 2`) jointly inhabits `LocalWidthDiagonalModel`. -/
theorem localWidthDiagonalModel_nonvacuity :
    ∃ _ : LocalWidthDiagonalModel (toyExamplePoly ℚ) 1 1 Bool 1 2 2,
      spdpRank (toyExamplePoly ℚ) 1 1 = 6 ∧
      Fintype.card Bool = 2 ∧
      Fintype.card (WordLe Bool 1) = 3 := by
  let w0 : WordLe Bool 1 := ⟨[], by decide⟩
  let w1 : WordLe Bool 1 := ⟨[false], by decide⟩
  let w2 : WordLe Bool 1 := ⟨[true], by decide⟩
  have hw01 : w0 ≠ w1 := by decide
  have hw02 : w0 ≠ w2 := by decide
  have hw12 : w1 ≠ w2 := by decide
  have huniv : (Finset.univ : Finset (WordLe Bool 1)) = {w0, w1, w2} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases w with ⟨l, hl⟩
    cases l with
    | nil => left; rfl
    | cons b rest =>
      cases rest with
      | nil => cases b <;> [right; right] <;> simp [w1, w2]
      | cons _ _ => simp at hl
  let hA : ProfileHistogram Bool 1 2 :=
    ⟨fun w ↦ if w = w0 then 1 else if w = w1 then 1 else 0, by
      rw [huniv]
      simp [hw01, hw02, hw12, hw01.symm, hw02.symm, hw12.symm]⟩
  let hB : ProfileHistogram Bool 1 2 :=
    ⟨fun w ↦ if w = w0 then 1 else if w = w2 then 1 else 0, by
      rw [huniv]
      simp [hw01, hw02, hw12, hw01.symm, hw02.symm]⟩
  let colTy := mlBasisIdx (Fin 3) (ambientDeg (toyExamplePoly ℚ) 1 1)
  let rProf : SPDPRowIdx (Fin 3) 1 1 → ProfileHistogram Bool 1 2 :=
    fun r ↦ if r.derivSet = {1} then hB else hA
  let Vsub (h : ProfileHistogram Bool 1 2) : Submodule ℚ (colTy → ℚ) :=
    Submodule.span ℚ { v | ∃ r : SPDPRowIdx (Fin 3) 1 1, rProf r = h ∧
      (spdpMatrix (toyExamplePoly ℚ) 1 1).row r = v }
  have hdimA : Module.finrank ℚ (Vsub hA) ≤
      Module.finrank ℚ (blockSymTensorSpace ℚ hA.count (fun _ ↦ 2)) := by
    have hdimSym : Module.finrank ℚ (blockSymTensorSpace ℚ hA.count (fun _ ↦ 2)) = 4 := by
      rw [finrank_blockSymTensorSpace _ _ (fun _ ↦ by decide), huniv]
      simp [hA, hw01, hw02, hw12, hw01.symm, hw02.symm, hw12.symm]
    rw [hdimSym]
    let gen4 : { T : Finset (Fin 3) // T.card ≤ 1 } → (colTy → ℚ) :=
      fun T ↦ (spdpMatrix (toyExamplePoly ℚ) 1 1).row ⟨{0}, Finset.card_singleton 0, T.1, T.2⟩
    have hle : Vsub hA ≤ Submodule.span ℚ (Set.range gen4) := by
      dsimp only [Vsub]
      rw [Submodule.span_le]
      rintro v ⟨r, hr, rfl⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 r.derivCard
      have hne1 : r.derivSet ≠ {1} := by
        intro heq
        have hBA : hB = hA := by simpa [rProf, heq] using hr
        have h10 := congrArg (fun h : ProfileHistogram Bool 1 2 ↦ h.count w1) hBA
        simp [hA, hB, hw01.symm, hw12] at h10
      have hi_cases : i = 0 ∨ i = 2 := by
        fin_cases i
        · left; rfl
        · exact (hne1 hi).elim
        · right; rfl
      refine Submodule.subset_span ⟨⟨r.shiftSet, r.shiftCard⟩, ?_⟩
      ext b
      simp only [gen4, Matrix.row_apply, spdpMatrix_apply, spdpGen_eq]
      rcases hi_cases with rfl | rfl
      · rw [hi]
      · rw [hi, setPDeriv_singleton, setPDeriv_singleton, toyExamplePoly_pderiv_0,
          toyExamplePoly_pderiv_2]
    have hcard4 : Fintype.card { T : Finset (Fin 3) // T.card ≤ 1 } = 4 := by
      rw [card_mlBasisIdx 1, Fintype.card_fin]; decide
    exact (Submodule.finrank_mono hle).trans
      ((finrank_span_le_card _).trans (by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans_eq hcard4))
  have hdimB : Module.finrank ℚ (Vsub hB) ≤
      Module.finrank ℚ (blockSymTensorSpace ℚ hB.count (fun _ ↦ 2)) := by
    have hdimSym : Module.finrank ℚ (blockSymTensorSpace ℚ hB.count (fun _ ↦ 2)) = 4 := by
      rw [finrank_blockSymTensorSpace _ _ (fun _ ↦ by decide), huniv]
      simp [hB, hw01, hw02, hw12, hw01.symm, hw02.symm]
    rw [hdimSym]
    let gen4 : { T : Finset (Fin 3) // T.card ≤ 1 } → (colTy → ℚ) :=
      fun T ↦ (spdpMatrix (toyExamplePoly ℚ) 1 1).row ⟨{1}, Finset.card_singleton 1, T.1, T.2⟩
    have hle : Vsub hB ≤ Submodule.span ℚ (Set.range gen4) := by
      dsimp only [Vsub]
      rw [Submodule.span_le]
      rintro v ⟨r, hr, rfl⟩
      have heq1 : r.derivSet = {1} := by
        by_contra hne
        have hAB : hA = hB := by simpa [rProf, hne] using hr
        have h10 := congrArg (fun h : ProfileHistogram Bool 1 2 ↦ h.count w1) hAB
        simp [hA, hB, hw01.symm, hw12] at h10
      refine Submodule.subset_span ⟨⟨r.shiftSet, r.shiftCard⟩, ?_⟩
      ext b
      simp only [gen4, Matrix.row_apply, spdpMatrix_apply, spdpGen_eq, heq1]
    have hcard4 : Fintype.card { T : Finset (Fin 3) // T.card ≤ 1 } = 4 := by
      rw [card_mlBasisIdx 1, Fintype.card_fin]; decide
    exact (Submodule.finrank_mono hle).trans
      ((finrank_span_le_card _).trans (by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans_eq hcard4))
  have hexPhi : ∀ h : ProfileHistogram Bool 1 2,
      ∃ Φ : blockSymTensorSpace ℚ h.count (fun _ ↦ 2) →ₗ[ℚ] (colTy → ℚ),
        Vsub h ≤ LinearMap.range Φ := fun h ↦ by
    by_cases hhA : h = hA
    · subst hhA
      let bDom := Module.finBasis ℚ (blockSymTensorSpace ℚ hA.count (fun _ ↦ 2))
      let bCod := Module.finBasis ℚ (Vsub hA)
      let Φ : blockSymTensorSpace ℚ hA.count (fun _ ↦ 2) →ₗ[ℚ] (colTy → ℚ) :=
        (Vsub hA).subtype.comp
          (bDom.constr ℚ fun i ↦ if hi : i.1 < Module.finrank ℚ (Vsub hA) then bCod ⟨i.1,
            hi⟩ else 0)
      refine ⟨Φ, fun v hv ↦ ?_⟩
      let v' : Vsub hA := ⟨v, hv⟩
      let u : blockSymTensorSpace ℚ hA.count (fun _ ↦ 2) :=
        ∑ j : Fin (Module.finrank ℚ (Vsub hA)),
          bCod.repr v' j • bDom ⟨j.1, lt_of_lt_of_le j.2 hdimA⟩
      refine ⟨u, ?_⟩
      have hu : Φ u = ∑ j : Fin (Module.finrank ℚ (Vsub hA)),
          bCod.repr v' j • (bCod j : colTy → ℚ) := by
        simp only [u, Φ, map_sum, map_smul, LinearMap.comp_apply, Module.Basis.constr_basis,
          Submodule.coe_subtype]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [j.2]
      rw [hu]
      have hv0 := congrArg Subtype.val (bCod.sum_repr v')
      simp only [Submodule.coe_sum, SetLike.val_smul] at hv0
      exact hv0
    · by_cases hhB : h = hB
      · subst hhB
        let bDom := Module.finBasis ℚ (blockSymTensorSpace ℚ hB.count (fun _ ↦ 2))
        let bCod := Module.finBasis ℚ (Vsub hB)
        let Φ : blockSymTensorSpace ℚ hB.count (fun _ ↦ 2) →ₗ[ℚ] (colTy → ℚ) :=
          (Vsub hB).subtype.comp
            (bDom.constr ℚ fun i ↦ if hi : i.1 < Module.finrank ℚ (Vsub hB) then bCod ⟨i.1,
              hi⟩ else 0)
        refine ⟨Φ, fun v hv ↦ ?_⟩
        let v' : Vsub hB := ⟨v, hv⟩
        let u : blockSymTensorSpace ℚ hB.count (fun _ ↦ 2) :=
          ∑ j : Fin (Module.finrank ℚ (Vsub hB)),
            bCod.repr v' j • bDom ⟨j.1, lt_of_lt_of_le j.2 hdimB⟩
        refine ⟨u, ?_⟩
        have hu : Φ u = ∑ j : Fin (Module.finrank ℚ (Vsub hB)),
            bCod.repr v' j • (bCod j : colTy → ℚ) := by
          simp only [u, Φ, map_sum, map_smul, LinearMap.comp_apply, Module.Basis.constr_basis,
            Submodule.coe_subtype]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [j.2]
        rw [hu]
        have hv0 := congrArg Subtype.val (bCod.sum_repr v')
        simp only [Submodule.coe_sum, SetLike.val_smul] at hv0
        exact hv0
      · refine ⟨0, ?_⟩
        dsimp only [Vsub]
        rw [Submodule.span_le]
        rintro _ ⟨r, hr, rfl⟩
        exfalso
        by_cases h1 : r.derivSet = {1}
        · exact hhB (by simpa [rProf, h1] using hr.symm)
        · exact hhA (by simpa [rProf, h1] using hr.symm)
  choose Φ hΦ using hexPhi
  refine ⟨⟨rProf, fun _ ↦ 2, fun _ ↦ by decide, fun _ ↦ by decide, Φ, fun r ↦
      hΦ (rProf r) (Submodule.subset_span ⟨r, rfl, rfl⟩)⟩,
    toyExamplePoly_spdpRank (by norm_num), by decide, by rw [card_wordLe]; decide⟩

end Papers.arxiv_2512_20729
