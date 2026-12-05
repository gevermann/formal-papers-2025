module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Lichtner, Pascal Bergsträßer, Moses
   Ganardi, Anthony W. Lin, Georg Zetzsche, "Fast Ramsey Quantifier Elimination in LIRA (with
   applications to liveness checking)", arXiv:2511.05323, https://arxiv.org/abs/2511.05323.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05323.LiraSyntax
import Papers.arxiv_2511_05323.LiraPrelims
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ramsey Quantifier Elimination in Quantifier-Free Mixed LIRA, LIA, and LRA

This module proves soundness and completeness of `elimRamseyLIRA` (`LiraSyntax.lean`), establishing
linear-size Ramsey quantifier elimination for quantifier-free mixed LIRA (`ℤ^{k₁} × ℝ^{k₂}`) with
`<`, `≤`, `=`, and positive-modulus divisibility constraints, together with pure LIA and pure LRA
specializations and the worked LIA elimination example from Section 2.2 (`main.tex:231-238`).

## Main results

* `Papers.arxiv_2511_05323.ramseyExists_lira_iff_elim`: Soundness and completeness of
  `elimRamseyLIRA` for every quantifier-free mixed LIRA formula `φ(x, y, z)`.
* `Papers.arxiv_2511_05323.ramseyExists_lia_iff_elim`: Pure LIA specialization (`k₂ = 0`).
* `Papers.arxiv_2511_05323.ramseyExists_lra_iff_elim`: Pure LRA specialization (`k₁ = 0`).
* `Papers.arxiv_2511_05323.section2_2_example_iff_arithProg` and
  `Papers.arxiv_2511_05323.section2_2_example_iff_existsLia`: Exact equivalences for the worked
  LIA example `φ(x, y, z) := y₁ > x₁ ∧ x₁ + x₂ < z` in Section 2.2 (`main.tex:231-238`).
-/

public section

namespace Papers.arxiv_2511_05323

open Filter Topology

/-- Normalized inequality item `(form, isStrict)` extracted from `LiraAtom` (`eq f` expands to
non-strict `f` and `f.neg`). -/
private def expandIneqs {k₁ k₂ p₁ p₂ : ℕ} :
    List (LiraAtom k₁ k₂ p₁ p₂) → List (LiraLinForm k₁ k₂ p₁ p₂ × Bool)
  | [] => []
  | .le f :: rest => (f, false) :: expandIneqs rest
  | .lt f :: rest => (f, true) :: expandIneqs rest
  | .eq f :: rest => (f, false) :: (f.neg, false) :: expandIneqs rest
  | .dvd _ :: rest => expandIneqs rest
  | .notDvd _ :: rest => expandIneqs rest

private theorem expandIneqs_holds {k₁ k₂ p₁ p₂ : ℕ}
    (S : List (LiraAtom k₁ k₂ p₁ p₂))
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ))
    (hS : ∀ a ∈ S, a.eval x y z) :
    ∀ p ∈ expandIneqs S, if p.2 then p.1.evalDiff x y z < 0 else p.1.evalDiff x y z ≤ 0 := by
  induction S with
  | nil => intro _ hp; simp [expandIneqs] at hp
  | cons a rest ih =>
    have hrest := ih (fun b hb => hS b (by simp [hb]))
    have ha := hS a (by simp)
    cases a with
    | le f =>
      intro p hp
      simp only [expandIneqs, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simpa using ha
      · exact hrest p hp
    | lt f =>
      intro p hp
      simp only [expandIneqs, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simpa using ha
      · exact hrest p hp
    | eq f =>
      intro p hp
      simp only [expandIneqs, List.mem_cons] at hp
      simp only [LiraAtom.eval_eq] at ha
      rcases hp with rfl | rfl | hp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact le_of_eq ha
      · simp only [Bool.false_eq_true, ↓reduceIte, LiraLinForm.evalDiff_neg]
        linarith
      · exact hrest p hp
    | dvd _ => exact hrest
    | notDvd _ => exact hrest

private theorem mem_expandIneqs_of_mem {k₁ k₂ p₁ p₂ : ℕ}
    (S : List (LiraAtom k₁ k₂ p₁ p₂)) {a : LiraAtom k₁ k₂ p₁ p₂} (ha : a ∈ S) :
    match a with
    | .le f => (f, false) ∈ expandIneqs S
    | .lt f => (f, true) ∈ expandIneqs S
    | .eq f => (f, false) ∈ expandIneqs S ∧ (f.neg, false) ∈ expandIneqs S
    | _ => True := by
  induction S with
  | nil => simp at ha
  | cons b rest ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hrest
    · cases a <;> simp [expandIneqs]
    · have hprev := ih hrest
      cases b <;> cases a <;> simp only [expandIneqs, List.mem_cons] at hprev ⊢ <;> tauto

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem eventually_forall_mem_list {α : Type*} (L : List α) (P : α → ℕ → Prop)
    (h : ∀ x ∈ L, ∀ᶠ n in atTop, P x n) :
    ∀ᶠ n in atTop, ∀ x ∈ L, P x n := by
  induction L with
  | nil => exact Eventually.of_forall fun _ _ hx => by simp at hx
  | cons a rest ih =>
    have ha := h a (by simp)
    have hrest := ih (fun x hx => h x (by simp [hx]))
    filter_upwards [ha, hrest] with n hna hnrest x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hna
    · exact hnrest x hx

/-- **Forward Cube Theorem for Mixed LIRA**:
Every infinite directed clique in `ℤ^{k₁} × ℝ^{k₂}` satisfying a finite list `S` of `LiraAtom`s
yields a witness `(uZ, wInfZ, uR, wInfR, w0)` with nonzero direction, `M ∣ wInfZ`, and every
eliminated atom `a.elim` satisfied. -/
private theorem lira_cube_forward {k₁ k₂ p₁ p₂ : ℕ}
    (S : List (LiraAtom k₁ k₂ p₁ p₂)) (M : ℕ+)
    (hMod : ∀ a ∈ S, a.modulus.1 ∣ M.1)
    (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ))
    (hRam : RamseyExists (fun x y => ∀ a ∈ S, a.eval x y z)) :
    ∃ (uZ wInfZ : Fin k₁ → ℤ) (uR wInfR w0 : Fin k₂ → ℝ),
      (wInfZ ≠ 0 ∨ wInfR ≠ 0 ∨ w0 ≠ 0) ∧
      (∀ i : Fin k₁, (M : ℤ) ∣ wInfZ i) ∧
      (∀ a ∈ S, a.elim.eval
        (Sum.elim (Sum.elim uZ wInfZ) z.1)
        (Sum.elim (Sum.elim (Sum.elim uR wInfR) w0) z.2)) := by
  classical
  obtain ⟨v0, hv0_inj, hv0_cl⟩ := ramseyExists_iff.mp hRam
  -- Step 1: Thin so integer coordinates are constant mod M.
  obtain ⟨σ₀, hσ₀, hmod₀⟩ := exists_strictMono_const_mod (fun n => (v0 n).1) M
  let v1 : ℕ → (Fin k₁ → ℤ) × (Fin k₂ → ℝ) := v0 ∘ σ₀
  have hv1_inj : Function.Injective v1 := hv0_inj.comp hσ₀.injective
  have hv1_cl : ∀ i j, i < j → ∀ a ∈ S, a.eval (v1 i) (v1 j) z :=
    fun i j hij => hv0_cl _ _ (hσ₀ hij)
  have hv1_mod : ∀ n, ∀ i : Fin k₁, (M : ℤ) ∣ ((v1 n).1 i - (v1 0).1 i) := hmod₀
  -- Step 2: Expand inequalities and define a/b functionals.
  let C : List (LiraLinForm k₁ k₂ p₁ p₂ × Bool) := expandIneqs S
  let evalA : LiraLinForm k₁ k₂ p₁ p₂ → (Fin k₁ → ℤ) × (Fin k₂ → ℝ) → ℝ := fun f x =>
    (∑ i, (f.aZ i : ℝ) * (x.1 i : ℝ)) + (∑ j, (f.aR j : ℝ) * x.2 j)
  let evalB : LiraLinForm k₁ k₂ p₁ p₂ → (Fin k₁ → ℤ) × (Fin k₂ → ℝ) → ℝ := fun f y =>
    (∑ i, (f.bZ i : ℝ) * (y.1 i : ℝ)) + (∑ j, (f.bR j : ℝ) * y.2 j)
  let constZ : LiraLinForm k₁ k₂ p₁ p₂ → ℝ := fun f =>
    (∑ i, (f.cZ i : ℝ) * (z.1 i : ℝ)) + (∑ j, (f.cR j : ℝ) * z.2 j) - (f.rhs : ℝ)
  have heval_split : ∀ (f : LiraLinForm k₁ k₂ p₁ p₂) x y,
      f.evalDiff x y z = evalA f x + evalB f y + constZ f := by
    intro f x y
    simp only [LiraLinForm.evalDiff_eq, evalA, evalB, constZ]
    ring
  let v2 : ℕ → (Fin k₁ → ℤ) × (Fin k₂ → ℝ) := fun n => v1 (n + 1)
  have hB_bdd : ∀ g ∈ C.map (fun p n => evalB p.1 (v2 n)), ∃ B : ℝ, ∀ n, g n ≤ B := by
    intro g hg
    simp only [List.mem_map] at hg
    rcases hg with ⟨p, hp, rfl⟩
    refine ⟨-evalA p.1 (v1 0) - constZ p.1, fun n => ?_⟩
    have hcl := expandIneqs_holds S (v1 0) (v1 (n + 1)) z (hv1_cl 0 (n + 1) (Nat.succ_pos n)) p hp
    have hle : p.1.evalDiff (v1 0) (v1 (n + 1)) z ≤ 0 := by
      cases hp2 : p.2 <;> simp only [hp2, Bool.false_eq_true, ↓reduceIte] at hcl
      · exact hcl
      · exact le_of_lt hcl
    rw [heval_split] at hle
    linarith
  obtain ⟨σ₁, hσ₁, hB_lim⟩ := exists_strictMono_forall_tendsto _ hB_bdd
  let v3 : ℕ → (Fin k₁ → ℤ) × (Fin k₂ → ℝ) := v2 ∘ σ₁
  have hv3_inj : Function.Injective v3 :=
    (hv1_inj.comp (fun _ _ h => Nat.succ.inj h)).comp hσ₁.injective
  have hv3_cl : ∀ i j, i < j → ∀ a ∈ S, a.eval (v3 i) (v3 j) z :=
    fun i j hij => hv1_cl _ _ (Nat.succ_lt_succ (hσ₁ hij))
  have hv3_mod : ∀ i j, ∀ r : Fin k₁, (M : ℤ) ∣ ((v3 j).1 r - (v3 i).1 r) := by
    intro i j r
    have hsub : (v3 j).1 r - (v3 i).1 r =
        ((v1 (σ₁ j + 1)).1 r - (v1 0).1 r) - ((v1 (σ₁ i + 1)).1 r - (v1 0).1 r) := by
      dsimp only [v3, v2, Function.comp_apply]
      ring
    rw [hsub]
    exact dvd_sub (hv1_mod _ r) (hv1_mod _ r)
  let bConvPred : LiraLinForm k₁ k₂ p₁ p₂ × Bool → Prop :=
    fun p => ∃ β : ℝ, Tendsto (fun n => evalB p.1 (v3 n)) atTop (𝓝 β)
  let C_bConv : List (LiraLinForm k₁ k₂ p₁ p₂ × Bool) := C.filter (fun p => decide (bConvPred p))
  have hA_bdd : ∀ g ∈ C_bConv.map (fun p n => evalA p.1 (v3 n)), ∃ B : ℝ, ∀ n, g n ≤ B := by
    intro g hg
    simp only [List.mem_map] at hg
    rcases hg with ⟨p, hp, rfl⟩
    simp only [C_bConv, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨hpC, β, hβ⟩ := hp
    refine ⟨-β - constZ p.1, fun n => ?_⟩
    have hle_j : ∀ j, n < j → evalA p.1 (v3 n) + evalB p.1 (v3 j) + constZ p.1 ≤ 0 := by
      intro j hnj
      have hcl := expandIneqs_holds S (v3 n) (v3 j) z (hv3_cl n j hnj) p hpC
      rw [← heval_split]
      cases hp2 : p.2 <;> simp only [hp2, Bool.false_eq_true, ↓reduceIte] at hcl
      · exact hcl
      · exact le_of_lt hcl
    have hlim_j : Tendsto (fun j => evalA p.1 (v3 n) + evalB p.1 (v3 j) + constZ p.1)
        atTop (𝓝 (evalA p.1 (v3 n) + β + constZ p.1)) :=
      (hβ.const_add _).add_const _
    have hle_lim : evalA p.1 (v3 n) + β + constZ p.1 ≤ 0 :=
      le_of_tendsto hlim_j (eventually_atTop.mpr ⟨n + 1, fun j hj => hle_j j (by omega)⟩)
    linarith
  obtain ⟨σ₂, hσ₂, hA_lim⟩ := exists_strictMono_forall_tendsto _ hA_bdd
  let v4 : ℕ → (Fin k₁ → ℤ) × (Fin k₂ → ℝ) := v3 ∘ σ₂
  have hv4_inj : Function.Injective v4 := hv3_inj.comp hσ₂.injective
  have hv4_cl : ∀ i j, i < j → ∀ a ∈ S, a.eval (v4 i) (v4 j) z :=
    fun i j hij => hv3_cl _ _ (hσ₂ hij)
  have hv4_mod : ∀ i j, ∀ r : Fin k₁, (M : ℤ) ∣ ((v4 j).1 r - (v4 i).1 r) :=
    fun i j r => hv3_mod (σ₂ i) (σ₂ j) r
  let aConvPred : LiraLinForm k₁ k₂ p₁ p₂ × Bool → Prop :=
    fun p => bConvPred p ∧ ∃ α : ℝ, Tendsto (fun n => evalA p.1 (v4 n)) atTop (𝓝 α)
  let C_aConv : List (LiraLinForm k₁ k₂ p₁ p₂ × Bool) := C.filter (fun p => decide (aConvPred p))
  let convB : List ((Fin k₁ → ℚ) × (Fin k₂ → ℚ) × ℝ) :=
    C_bConv.map fun p => (p.1.bZ, p.1.bR,
      if h : ∃ β : ℝ, Tendsto (fun n => evalB p.1 (v4 n)) atTop (𝓝 β) then
        Classical.choose h
      else 0)
  let convA : List ((Fin k₁ → ℚ) × (Fin k₂ → ℚ) × ℝ) :=
    C_aConv.map fun p => (p.1.aZ, p.1.aR,
      if h : ∃ α : ℝ, Tendsto (fun n => evalA p.1 (v4 n)) atTop (𝓝 α) then
        Classical.choose h
      else 0)
  let convList : List ((Fin k₁ → ℚ) × (Fin k₂ → ℚ) × ℝ) := convB ++ convA
  let m : ℕ := convList.length
  let MZ : Matrix (Fin m) (Fin k₁) ℚ := fun r => (convList.get r).1
  let MR : Matrix (Fin m) (Fin k₂) ℚ := fun r => (convList.get r).2.1
  let γ : Fin m → ℝ := fun r => (convList.get r).2.2
  have hconv_lim : ∀ r : Fin m, Tendsto
      (fun n => (∑ i, (MZ r i : ℝ) * ((v4 n).1 i : ℝ)) + (∑ j, (MR r j : ℝ) * (v4 n).2 j))
      atTop (𝓝 (γ r)) := by
    intro r
    have hmem : convList.get r ∈ convList := List.get_mem _ _
    simp only [convList, List.mem_append] at hmem
    rcases hmem with hB | hA
    · simp only [convB, List.mem_map] at hB
      rcases hB with ⟨p, hp, heq⟩
      have hbp : bConvPred p := (List.mem_filter.mp hp).2 |> of_decide_eq_true
      obtain ⟨β, hβ⟩ := hbp
      have hex : ∃ β' : ℝ, Tendsto (fun n => evalB p.1 (v4 n)) atTop (𝓝 β') :=
        ⟨β, hβ.comp hσ₂.tendsto_atTop⟩
      have hspec := Classical.choose_spec hex
      have hr1 : MZ r = p.1.bZ := by change ((convB ++ convA).get r).1 = _; rw [← heq]
      have hr2 : MR r = p.1.bR := by change ((convB ++ convA).get r).2.1 = _; rw [← heq]
      have hr3 : γ r = Classical.choose hex := by
        change ((convB ++ convA).get r).2.2 = _; rw [← heq]; simp [hex]
      rw [hr1, hr2, hr3]
      exact hspec
    · simp only [convA, List.mem_map] at hA
      rcases hA with ⟨p, hp, heq⟩
      have hap : aConvPred p := (List.mem_filter.mp hp).2 |> of_decide_eq_true
      have hex : ∃ α' : ℝ, Tendsto (fun n => evalA p.1 (v4 n)) atTop (𝓝 α') := hap.2
      have hspec := Classical.choose_spec hex
      have hr1 : MZ r = p.1.aZ := by change ((convB ++ convA).get r).1 = _; rw [← heq]
      have hr2 : MR r = p.1.aR := by change ((convB ++ convA).get r).2.1 = _; rw [← heq]
      have hr3 : γ r = Classical.choose hex := by
        change ((convB ++ convA).get r).2.2 = _; rw [← heq]; simp [hex]
      rw [hr1, hr2, hr3]
      exact hspec
  -- Step 3: Discrete-lattice limit decomposition.
  obtain ⟨N₀, uR, pR, qR, hu_eq, hv_decomp, hp_ker, hq_zero⟩ :=
    lira_limit_decomp MZ MR (fun n => (v4 n).1) (fun n => (v4 n).2) γ hconv_lim
  let uZ : Fin k₁ → ℤ := (v4 N₀).1
  let pZ : ℕ → Fin k₁ → ℤ := fun n i => (v4 (n + N₀)).1 i - uZ i
  let v5 : ℕ → (Fin k₁ → ℤ) × (Fin k₂ → ℝ) := fun n => v4 (n + N₀)
  have hB_u_ker : ∀ p ∈ C_bConv,
      Tendsto (fun n => evalB p.1 (v5 n)) atTop (𝓝 (evalB p.1 (uZ, uR))) ∧
      ∀ n, evalB p.1 (pZ n, pR n) = 0 := by
    intro p hp
    have hbp : bConvPred p := (List.mem_filter.mp hp).2 |> of_decide_eq_true
    obtain ⟨β, hβ⟩ := hbp
    have hex : ∃ β' : ℝ, Tendsto (fun n => evalB p.1 (v4 n)) atTop (𝓝 β') :=
      ⟨β, hβ.comp hσ₂.tendsto_atTop⟩
    let entry := (p.1.bZ, p.1.bR,
      if h : ∃ β' : ℝ, Tendsto (fun n => evalB p.1 (v4 n)) atTop (𝓝 β') then
        Classical.choose h
      else 0)
    have hmem : entry ∈ convList :=
      List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
    have hMZ : MZ r = p.1.bZ := by change (convList.get r).1 = _; rw [hr]
    have hMR : MR r = p.1.bR := by change (convList.get r).2.1 = _; rw [hr]
    have hγr : γ r = Classical.choose hex := by
      change (convList.get r).2.2 = _; rw [hr]; simp [entry, hex]
    have hu : evalB p.1 (uZ, uR) = Classical.choose hex := by
      have := hu_eq r
      rw [hMZ, hMR, hγr] at this
      exact this
    refine ⟨?_, fun n => ?_⟩
    · rw [hu]
      exact (Classical.choose_spec hex).comp (tendsto_add_atTop_nat N₀)
    · have := hp_ker n r
      rw [hMZ, hMR] at this
      exact this
  have hA_u_ker : ∀ p ∈ C_aConv,
      Tendsto (fun n => evalA p.1 (v5 n)) atTop (𝓝 (evalA p.1 (uZ, uR))) ∧
      ∀ n, evalA p.1 (pZ n, pR n) = 0 := by
    intro p hp
    have hap : aConvPred p := (List.mem_filter.mp hp).2 |> of_decide_eq_true
    have hex : ∃ α' : ℝ, Tendsto (fun n => evalA p.1 (v4 n)) atTop (𝓝 α') := hap.2
    let entry := (p.1.aZ, p.1.aR,
      if h : ∃ α' : ℝ, Tendsto (fun n => evalA p.1 (v4 n)) atTop (𝓝 α') then
        Classical.choose h
      else 0)
    have hmem : entry ∈ convList :=
      List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
    have hMZ : MZ r = p.1.aZ := by change (convList.get r).1 = _; rw [hr]
    have hMR : MR r = p.1.aR := by change (convList.get r).2.1 = _; rw [hr]
    have hγr : γ r = Classical.choose hex := by
      change (convList.get r).2.2 = _; rw [hr]; simp [entry, hex]
    have hu : evalA p.1 (uZ, uR) = Classical.choose hex := by
      have := hu_eq r
      rw [hMZ, hMR, hγr] at this
      exact this
    refine ⟨?_, fun n => ?_⟩
    · rw [hu]
      exact (Classical.choose_spec hex).comp (tendsto_add_atTop_nat N₀)
    · have := hp_ker n r
      rw [hMZ, hMR] at this
      exact this
  have hq_lin : ∀ (c : Fin k₂ → ℚ), Tendsto (fun n => ∑ j, (c j : ℝ) * qR n j) atTop (𝓝 0) := by
    intro c
    have := tendsto_finset_sum_real (Finset.univ : Finset (Fin k₂))
      (fun j n => (c j : ℝ) * qR n j) (fun j => (c j : ℝ) * 0)
      fun j _ => (hq_zero j).const_mul (c j : ℝ)
    simpa only [mul_zero, Finset.sum_const_zero] using this
  have hB_bot : ∀ p ∈ C, p ∉ C_bConv →
      Tendsto (fun n => evalB p.1 (pZ n, pR n)) atTop atBot := by
    intro p hpC hnot
    have hnotP : ¬ bConvPred p := fun hbp => hnot (List.mem_filter.mpr ⟨hpC, decide_eq_true hbp⟩)
    have hlimB := hB_lim (fun n => evalB p.1 (v2 n)) (List.mem_map.mpr ⟨p, hpC, rfl⟩)
    have hbot : Tendsto (fun n => evalB p.1 (v5 n)) atTop atBot := by
      rcases hlimB with hb | ⟨β, hβ⟩
      · exact hb.comp (hσ₂.tendsto_atTop.comp (tendsto_add_atTop_nat N₀))
      · exact absurd ⟨β, hβ⟩ hnotP
    have hsplit : ∀ n, evalB p.1 (pZ n, pR n) =
        evalB p.1 (v5 n) - evalB p.1 (uZ, uR) - ∑ j, (p.1.bR j : ℝ) * qR n j := by
      intro n
      have hvR := hv_decomp n
      simp only [evalB, pZ, v5, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
      have hsumR : ∑ j, (p.1.bR j : ℝ) * pR n j =
          (∑ j, (p.1.bR j : ℝ) * (v4 (n + N₀)).2 j) -
          (∑ j, (p.1.bR j : ℝ) * uR j) -
          (∑ j, (p.1.bR j : ℝ) * qR n j) := by
        have hpt : ∀ j, (p.1.bR j : ℝ) * pR n j =
            (p.1.bR j : ℝ) * (v4 (n + N₀)).2 j - (p.1.bR j : ℝ) * uR j -
              (p.1.bR j : ℝ) * qR n j := fun j => by
          rw [hvR j]
          ring
        simp only [hpt, Finset.sum_sub_distrib]
      rw [hsumR]
      ring
    simp only [hsplit]
    have hsub : Tendsto (fun n => evalB p.1 (v5 n) - evalB p.1 (uZ, uR)) atTop atBot :=
      hbot.atBot_add tendsto_const_nhds
    have := hsub.atBot_add (hq_lin p.1.bR).neg
    simpa only [sub_eq_add_neg] using this
  have hA_bot : ∀ p ∈ C_bConv, p ∉ C_aConv →
      Tendsto (fun n => evalA p.1 (pZ n, pR n)) atTop atBot := by
    intro p hpB hnot
    have hpC : p ∈ C := (List.mem_filter.mp hpB).1
    have hbp : bConvPred p := (List.mem_filter.mp hpB).2 |> of_decide_eq_true
    have hnotA : ¬ ∃ α : ℝ, Tendsto (fun n => evalA p.1 (v4 n)) atTop (𝓝 α) := fun hα =>
      hnot (List.mem_filter.mpr ⟨hpC, decide_eq_true ⟨hbp, hα⟩⟩)
    have hlimA := hA_lim (fun n => evalA p.1 (v3 n)) (List.mem_map.mpr ⟨p, hpB, rfl⟩)
    have hbot : Tendsto (fun n => evalA p.1 (v5 n)) atTop atBot := by
      rcases hlimA with ha | ⟨α, hα⟩
      · exact ha.comp (tendsto_add_atTop_nat N₀)
      · exact absurd ⟨α, hα⟩ hnotA
    have hsplit : ∀ n, evalA p.1 (pZ n, pR n) =
        evalA p.1 (v5 n) - evalA p.1 (uZ, uR) - ∑ j, (p.1.aR j : ℝ) * qR n j := by
      intro n
      have hvR := hv_decomp n
      simp only [evalA, pZ, v5, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
      have hsumR : ∑ j, (p.1.aR j : ℝ) * pR n j =
          (∑ j, (p.1.aR j : ℝ) * (v4 (n + N₀)).2 j) -
          (∑ j, (p.1.aR j : ℝ) * uR j) -
          (∑ j, (p.1.aR j : ℝ) * qR n j) := by
        have hpt : ∀ j, (p.1.aR j : ℝ) * pR n j =
            (p.1.aR j : ℝ) * (v4 (n + N₀)).2 j - (p.1.aR j : ℝ) * uR j -
              (p.1.aR j : ℝ) * qR n j := fun j => by
          rw [hvR j]
          ring
        simp only [hpt, Finset.sum_sub_distrib]
      rw [hsumR]
      ring
    simp only [hsplit]
    have hsub : Tendsto (fun n => evalA p.1 (v5 n) - evalA p.1 (uZ, uR)) atTop atBot :=
      hbot.atBot_add tendsto_const_nhds
    have := hsub.atBot_add (hq_lin p.1.aR).neg
    simpa only [sub_eq_add_neg] using this
  have hEvNeg : ∀ᶠ n in atTop,
      (∀ p ∈ C, p ∉ C_bConv → evalB p.1 (pZ n, pR n) < 0) ∧
      (∀ p ∈ C_bConv, p ∉ C_aConv → evalA p.1 (pZ n, pR n) < 0) := by
    have h1 : ∀ᶠ n in atTop, ∀ p ∈ C, p ∉ C_bConv → evalB p.1 (pZ n, pR n) < 0 := by
      refine eventually_forall_mem_list C _ fun p hpC => ?_
      by_cases h : p ∉ C_bConv
      · filter_upwards [(tendsto_atBot.mp (hB_bot p hpC h)) (-1)] with n hn _
        linarith
      · exact Eventually.of_forall fun _ hnot => absurd hnot h
    have h2 : ∀ᶠ n in atTop, ∀ p ∈ C_bConv, p ∉ C_aConv → evalA p.1 (pZ n, pR n) < 0 := by
      refine eventually_forall_mem_list C_bConv _ fun p hpB => ?_
      by_cases h : p ∉ C_aConv
      · filter_upwards [(tendsto_atBot.mp (hA_bot p hpB h)) (-1)] with n hn _
        linarith
      · exact Eventually.of_forall fun _ hnot => absurd hnot h
    exact h1.and h2
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hEvNeg
  have hU_le : ∀ p ∈ C_aConv, p.1.evalDiff (uZ, uR) (uZ, uR) z ≤ 0 := by
    intro p hpA
    have hpC : p ∈ C := (List.mem_filter.mp hpA).1
    have hpB : p ∈ C_bConv :=
      List.mem_filter.mpr ⟨hpC, decide_eq_true (of_decide_eq_true (List.mem_filter.mp hpA).2).1⟩
    have hBlim := (hB_u_ker p hpB).1
    have hAlim := (hA_u_ker p hpA).1
    have hstep_i : ∀ i, evalA p.1 (v5 i) + evalB p.1 (uZ, uR) + constZ p.1 ≤ 0 := by
      intro i
      have hlim_j : Tendsto (fun j => evalA p.1 (v5 i) + evalB p.1 (v5 j) + constZ p.1)
          atTop (𝓝 (evalA p.1 (v5 i) + evalB p.1 (uZ, uR) + constZ p.1)) :=
        (hBlim.const_add _).add_const _
      refine le_of_tendsto hlim_j (eventually_atTop.mpr ⟨i + 1, fun j hj => ?_⟩)
      have hcl := expandIneqs_holds S (v5 i) (v5 j) z (hv4_cl _ _ (by omega)) p hpC
      rw [← heval_split]
      cases hp2 : p.2 <;> simp only [hp2, Bool.false_eq_true, ↓reduceIte] at hcl
      · exact hcl
      · exact le_of_lt hcl
    have hlim_i : Tendsto (fun i => evalA p.1 (v5 i) + evalB p.1 (uZ, uR) + constZ p.1)
        atTop (𝓝 (evalA p.1 (uZ, uR) + evalB p.1 (uZ, uR) + constZ p.1)) :=
      (hAlim.add_const _).add_const _
    rw [heval_split]
    exact le_of_tendsto hlim_i (Eventually.of_forall hstep_i)
  have hTight_q : ∀ p ∈ C_aConv, p.1.evalDiff (uZ, uR) (uZ, uR) z = 0 →
      ∀ i j, i < j →
        (if p.2 then (∑ r, (p.1.aR r : ℝ) * qR i r) + (∑ r, (p.1.bR r : ℝ) * qR j r) < 0
         else (∑ r, (p.1.aR r : ℝ) * qR i r) + (∑ r, (p.1.bR r : ℝ) * qR j r) ≤ 0) := by
    intro p hpA htight i j hij
    have hpC : p ∈ C := (List.mem_filter.mp hpA).1
    have hpB : p ∈ C_bConv :=
      List.mem_filter.mpr ⟨hpC, decide_eq_true (of_decide_eq_true (List.mem_filter.mp hpA).2).1⟩
    have hA0 := (hA_u_ker p hpA).2 i
    have hB0 := (hB_u_ker p hpB).2 j
    have hcl := expandIneqs_holds S (v5 i) (v5 j) z (hv4_cl _ _ (by omega)) p hpC
    have hEq : p.1.evalDiff (v5 i) (v5 j) z =
        (∑ r, (p.1.aR r : ℝ) * qR i r) + (∑ r, (p.1.bR r : ℝ) * qR j r) := by
      have hAi : evalA p.1 (v5 i) = evalA p.1 (uZ, uR) + ∑ r, (p.1.aR r : ℝ) * qR i r := by
        have hdecomp : evalA p.1 (v5 i) =
            evalA p.1 (uZ, uR) + evalA p.1 (pZ i, pR i) + ∑ r, (p.1.aR r : ℝ) * qR i r := by
          simp only [evalA, pZ, v5, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
          have hR : ∑ r, (p.1.aR r : ℝ) * (v4 (i + N₀)).2 r =
              (∑ r, (p.1.aR r : ℝ) * uR r) + (∑ r, (p.1.aR r : ℝ) * pR i r) +
                (∑ r, (p.1.aR r : ℝ) * qR i r) := by
            have hpt : ∀ r, (p.1.aR r : ℝ) * (v4 (i + N₀)).2 r =
                (p.1.aR r : ℝ) * uR r + (p.1.aR r : ℝ) * pR i r +
                  (p.1.aR r : ℝ) * qR i r := fun r => by
              rw [hv_decomp i r]; ring
            simp only [hpt, Finset.sum_add_distrib]
          rw [hR]; ring
        rw [hdecomp, hA0, add_zero]
      have hBj : evalB p.1 (v5 j) = evalB p.1 (uZ, uR) + ∑ r, (p.1.bR r : ℝ) * qR j r := by
        have hdecomp : evalB p.1 (v5 j) =
            evalB p.1 (uZ, uR) + evalB p.1 (pZ j, pR j) + ∑ r, (p.1.bR r : ℝ) * qR j r := by
          simp only [evalB, pZ, v5, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
          have hR : ∑ r, (p.1.bR r : ℝ) * (v4 (j + N₀)).2 r =
              (∑ r, (p.1.bR r : ℝ) * uR r) + (∑ r, (p.1.bR r : ℝ) * pR j r) +
                (∑ r, (p.1.bR r : ℝ) * qR j r) := by
            have hpt : ∀ r, (p.1.bR r : ℝ) * (v4 (j + N₀)).2 r =
                (p.1.bR r : ℝ) * uR r + (p.1.bR r : ℝ) * pR j r +
                  (p.1.bR r : ℝ) * qR j r := fun r => by
              rw [hv_decomp j r]; ring
            simp only [hpt, Finset.sum_add_distrib]
          rw [hR]; ring
        rw [hdecomp, hB0, add_zero]
      rw [heval_split, hAi, hBj]
      rw [heval_split] at htight
      linarith
    rw [← hEq]
    exact hcl
  have hFinish : ∀ (nInf : ℕ) (w0 : Fin k₂ → ℝ),
      N₁ ≤ nInf →
      (pZ nInf ≠ 0 ∨ pR nInf ≠ 0 ∨ w0 ≠ 0) →
      (∀ p ∈ C_aConv, p.1.evalDiff (uZ, uR) (uZ, uR) z = 0 →
        if p.2 then
          (∑ r, (p.1.aR r : ℝ) * w0 r) < 0 ∨
            ((∑ r, (p.1.aR r : ℝ) * w0 r) = 0 ∧ (∑ r, (p.1.bR r : ℝ) * w0 r) < 0)
        else
          (∑ r, (p.1.aR r : ℝ) * w0 r) < 0 ∨
            ((∑ r, (p.1.aR r : ℝ) * w0 r) = 0 ∧ (∑ r, (p.1.bR r : ℝ) * w0 r) ≤ 0)) →
      ∃ (uZ' wInfZ : Fin k₁ → ℤ) (uR' wInfR w0' : Fin k₂ → ℝ),
        (wInfZ ≠ 0 ∨ wInfR ≠ 0 ∨ w0' ≠ 0) ∧
        (∀ i : Fin k₁, (M : ℤ) ∣ wInfZ i) ∧
        (∀ a ∈ S, a.elim.eval
          (Sum.elim (Sum.elim uZ' wInfZ) z.1)
          (Sum.elim (Sum.elim (Sum.elim uR' wInfR) w0') z.2)) := by
    intro nInf w0 hnInf hnz hqW
    refine ⟨uZ, pZ nInf, uR, pR nInf, w0, hnz, fun i => hv4_mod N₀ (nInf + N₀) i, fun a ha => ?_⟩
    have hC_lex : ∀ p ∈ C,
        if p.2 then
          (lex5LtFormula p.1.t1Expr p.1.t2Expr p.1.t3Expr p.1.t4Expr p.1.t5Expr).eval
            (Sum.elim (Sum.elim uZ (pZ nInf)) z.1)
            (Sum.elim (Sum.elim (Sum.elim uR (pR nInf)) w0) z.2)
        else
          (lex5LeFormula p.1.t1Expr p.1.t2Expr p.1.t3Expr p.1.t4Expr p.1.t5Expr).eval
            (Sum.elim (Sum.elim uZ (pZ nInf)) z.1)
            (Sum.elim (Sum.elim (Sum.elim uR (pR nInf)) w0) z.2) := by
      intro p hpC
      by_cases hpB : p ∈ C_bConv
      · have ht1 : evalB p.1 (pZ nInf, pR nInf) = 0 := (hB_u_ker p hpB).2 nInf
        by_cases hpA : p ∈ C_aConv
        · have ht2 : evalA p.1 (pZ nInf, pR nInf) = 0 := (hA_u_ker p hpA).2 nInf
          have ht3le : p.1.evalDiff (uZ, uR) (uZ, uR) z ≤ 0 := hU_le p hpA
          rcases lt_or_eq_of_le ht3le with ht3lt | ht3eq
          · cases hp2 : p.2
            · simp only [eval_lex5LeFormula, LiraLinForm.evalDiff_t1Expr,
                LiraLinForm.evalDiff_t2Expr, LiraLinForm.evalDiff_t3Expr]
              exact Or.inr ⟨ht1, Or.inr ⟨ht2, Or.inl ht3lt⟩⟩
            · simp only [eval_lex5LtFormula, LiraLinForm.evalDiff_t1Expr,
                LiraLinForm.evalDiff_t2Expr, LiraLinForm.evalDiff_t3Expr]
              exact Or.inr ⟨ht1, Or.inr ⟨ht2, Or.inl ht3lt⟩⟩
          · have hq := hqW p hpA ht3eq
            cases hp2 : p.2 <;> simp only [hp2, Bool.false_eq_true, ↓reduceIte] at hq ⊢
            · simp only [eval_lex5LeFormula, LiraLinForm.evalDiff_t1Expr,
                LiraLinForm.evalDiff_t2Expr, LiraLinForm.evalDiff_t3Expr,
                LiraLinForm.evalDiff_t4Expr, LiraLinForm.evalDiff_t5Expr]
              exact Or.inr ⟨ht1, Or.inr ⟨ht2, Or.inr ⟨ht3eq, hq⟩⟩⟩
            · simp only [eval_lex5LtFormula, LiraLinForm.evalDiff_t1Expr,
                LiraLinForm.evalDiff_t2Expr, LiraLinForm.evalDiff_t3Expr,
                LiraLinForm.evalDiff_t4Expr, LiraLinForm.evalDiff_t5Expr]
              exact Or.inr ⟨ht1, Or.inr ⟨ht2, Or.inr ⟨ht3eq, hq⟩⟩⟩
        · have ht2lt : evalA p.1 (pZ nInf, pR nInf) < 0 := (hN₁ nInf hnInf).2 p hpB hpA
          cases hp2 : p.2
          · simp only [eval_lex5LeFormula, LiraLinForm.evalDiff_t1Expr,
              LiraLinForm.evalDiff_t2Expr]
            exact Or.inr ⟨ht1, Or.inl ht2lt⟩
          · simp only [eval_lex5LtFormula, LiraLinForm.evalDiff_t1Expr,
              LiraLinForm.evalDiff_t2Expr]
            exact Or.inr ⟨ht1, Or.inl ht2lt⟩
      · have ht1lt : evalB p.1 (pZ nInf, pR nInf) < 0 := (hN₁ nInf hnInf).1 p hpC hpB
        cases hp2 : p.2
        · simp only [eval_lex5LeFormula, LiraLinForm.evalDiff_t1Expr]
          exact Or.inl ht1lt
        · simp only [eval_lex5LtFormula, LiraLinForm.evalDiff_t1Expr]
          exact Or.inl ht1lt
    cases a with
    | lt f =>
      have hmem : (f, true) ∈ C := mem_expandIneqs_of_mem S ha
      simpa [LiraAtom.elim_lt] using hC_lex (f, true) hmem
    | le f =>
      have hmem : (f, false) ∈ C := mem_expandIneqs_of_mem S ha
      simpa [LiraAtom.elim_le] using hC_lex (f, false) hmem
    | eq f =>
      have ⟨hmem1, hmem2⟩ : (f, false) ∈ C ∧ (f.neg, false) ∈ C := mem_expandIneqs_of_mem S ha
      have h1 := hC_lex (f, false) hmem1
      have h2 := hC_lex (f.neg, false) hmem2
      simp only [Bool.false_eq_true, ↓reduceIte, eval_lex5LeFormula, LiraLinForm.evalDiff_t1Expr,
        LiraLinForm.evalDiff_t2Expr, LiraLinForm.evalDiff_t3Expr, LiraLinForm.evalDiff_t4Expr,
        LiraLinForm.evalDiff_t5Expr, LiraLinForm.neg_aZ, LiraLinForm.neg_bZ, LiraLinForm.neg_aR,
        LiraLinForm.neg_bR, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib,
        LiraLinForm.evalDiff_neg] at h1 h2
      simp only [LiraAtom.elim_eq, eval_lex5EqFormula, LiraLinForm.evalDiff_t1Expr,
        LiraLinForm.evalDiff_t2Expr, LiraLinForm.evalDiff_t3Expr, LiraLinForm.evalDiff_t4Expr,
        LiraLinForm.evalDiff_t5Expr]
      rcases h1 with a1 | ⟨a1, a2 | ⟨a2, a3 | ⟨a3, a4 | ⟨a4, a5⟩⟩⟩⟩ <;>
        rcases h2 with b1 | ⟨b1, b2 | ⟨b2, b3 | ⟨b3, b4 | ⟨b4, b5⟩⟩⟩⟩ <;>
        first
        | linarith
        | exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    | dvd f =>
      have hcl := hv4_cl N₀ (N₀ + 1) (Nat.lt_succ_self N₀) (.dvd f) ha
      simp only [LiraAtom.eval_dvd] at hcl
      simp only [LiraAtom.elim_dvd, QfLiraFormula.eval_atom, QfLiraAtom.eval_dvd,
        LiaModForm.evalSum_elimExpr, LiaModForm.elimExpr_modulus]
      have hmM : (f.modulus : ℤ) ∣ (M : ℤ) := by
        have h : (LiraAtom.dvd (k₂ := k₂) (p₂ := p₂) f).modulus.1 ∣ M.1 := hMod (.dvd f) ha
        rw [LiraAtom.modulus_dvd] at h
        exact_mod_cast h
      have hdiff : f.evalSum (v4 N₀).1 (v4 (N₀ + 1)).1 z.1 - f.evalSum uZ uZ z.1 =
          ∑ r, f.bZ r * ((v4 (N₀ + 1)).1 r - (v4 N₀).1 r) := by
        simp only [LiaModForm.evalSum_eq, uZ, mul_sub, Finset.sum_sub_distrib]
        ring
      have hdSub : (f.modulus : ℤ) ∣
          f.evalSum (v4 N₀).1 (v4 (N₀ + 1)).1 z.1 - f.evalSum uZ uZ z.1 := by
        rw [hdiff]
        exact Finset.dvd_sum fun r _ =>
          dvd_mul_of_dvd_right (dvd_trans hmM (hv4_mod N₀ (N₀ + 1) r)) _
      have heq : f.evalSum uZ uZ z.1 =
          f.evalSum (v4 N₀).1 (v4 (N₀ + 1)).1 z.1 -
            (f.evalSum (v4 N₀).1 (v4 (N₀ + 1)).1 z.1 - f.evalSum uZ uZ z.1) := by ring
      rw [heq]
      exact dvd_sub hcl hdSub
    | notDvd f =>
      have hcl := hv4_cl N₀ (N₀ + 1) (Nat.lt_succ_self N₀) (.notDvd f) ha
      simp only [LiraAtom.eval_notDvd] at hcl
      simp only [LiraAtom.elim_notDvd, QfLiraFormula.eval_atom, QfLiraAtom.eval_notDvd,
        LiaModForm.evalSum_elimExpr, LiaModForm.elimExpr_modulus]
      have hmM : (f.modulus : ℤ) ∣ (M : ℤ) := by
        have h : (LiraAtom.notDvd (k₂ := k₂) (p₂ := p₂) f).modulus.1 ∣ M.1 := hMod (.notDvd f) ha
        rw [LiraAtom.modulus_notDvd] at h
        exact_mod_cast h
      have hdiff : f.evalSum (v4 N₀).1 (v4 (N₀ + 1)).1 z.1 - f.evalSum uZ uZ z.1 =
          ∑ r, f.bZ r * ((v4 (N₀ + 1)).1 r - (v4 N₀).1 r) := by
        simp only [LiaModForm.evalSum_eq, uZ, mul_sub, Finset.sum_sub_distrib]
        ring
      have hdSub : (f.modulus : ℤ) ∣
          f.evalSum (v4 N₀).1 (v4 (N₀ + 1)).1 z.1 - f.evalSum uZ uZ z.1 := by
        rw [hdiff]
        exact Finset.dvd_sum fun r _ =>
          dvd_mul_of_dvd_right (dvd_trans hmM (hv4_mod N₀ (N₀ + 1) r)) _
      intro hd
      apply hcl
      have heq : f.evalSum (v4 N₀).1 (v4 (N₀ + 1)).1 z.1 =
          f.evalSum uZ uZ z.1 +
            (f.evalSum (v4 N₀).1 (v4 (N₀ + 1)).1 z.1 - f.evalSum uZ uZ z.1) := by ring
      rw [heq]
      exact dvd_add hd hdSub
  -- Step 5: Subcase A (qR n = 0 infinitely often) vs Subcase B (qR n ≠ 0 eventually).
  let Zq : Set ℕ := {n | qR n = 0}
  by_cases hZq : Zq.Infinite
  · obtain ⟨n₁, hn₁Z, hn₁ge⟩ : ∃ n₁ ∈ Zq, N₁ ≤ n₁ := by
      have hinf : (Zq \ Set.Iio N₁).Infinite := hZq.sdiff (Set.finite_Iio N₁)
      obtain ⟨n₁, hn₁⟩ := hinf.nonempty
      exact ⟨n₁, hn₁.1, not_lt.mp hn₁.2⟩
    obtain ⟨n₂, hn₂Z, hn₂gt⟩ : ∃ n₂ ∈ Zq, n₁ < n₂ := by
      have hinf : (Zq \ Set.Iic n₁).Infinite := hZq.sdiff (Set.finite_Iic n₁)
      obtain ⟨n₂, hn₂⟩ := hinf.nonempty
      exact ⟨n₂, hn₂.1, not_le.mp hn₂.2⟩
    have hneq_v : v5 n₁ ≠ v5 n₂ := fun h => by
      have := hv4_inj h
      omega
    have hchoose : ∃ nInf, N₁ ≤ nInf ∧ (pZ nInf ≠ 0 ∨ pR nInf ≠ 0) := by
      by_cases h1 : pZ n₁ = 0 ∧ pR n₁ = 0
      · refine ⟨n₂, le_trans hn₁ge hn₂gt.le, ?_⟩
        by_contra h2
        push Not at h2
        apply hneq_v
        apply Prod.ext
        · funext i
          have h1i : (v5 n₁).1 i - uZ i = 0 := congr_fun h1.1 i
          have h2i : (v5 n₂).1 i - uZ i = 0 := congr_fun h2.1 i
          linarith
        · funext j
          rw [hv_decomp n₁ j, hv_decomp n₂ j, congr_fun h1.2 j, congr_fun h2.2 j,
            congr_fun hn₁Z j, congr_fun hn₂Z j]
      · exact ⟨n₁, hn₁ge, not_and_or.mp h1⟩
    obtain ⟨nInf, hnInf, hnz⟩ := hchoose
    refine hFinish nInf 0 hnInf (by
      rcases hnz with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)) ?_
    intro p hpA htight
    have hq0 := hTight_q p hpA htight n₁ n₂ hn₂gt
    rw [hn₁Z, hn₂Z] at hq0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hq0 ⊢
    cases hp2 : p.2 <;> simp only [hp2, Bool.false_eq_true, ↓reduceIte] at hq0 ⊢
    · exact Or.inr ⟨trivial, le_rfl⟩
    · exact absurd hq0 (lt_irrefl 0)
  · have hfin : Zq.Finite := Set.not_infinite.mp hZq
    obtain ⟨N₂, hN₂⟩ : ∃ N₂, ∀ n ≥ N₂, qR n ≠ 0 := by
      by_cases hne : hfin.toFinset.Nonempty
      · refine ⟨hfin.toFinset.max' hne + 1, fun n hn h0 => ?_⟩
        have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr h0
        have hle := Finset.le_max' hfin.toFinset n hmem
        omega
      · refine ⟨0, fun n _ h0 => hne ⟨n, hfin.mem_toFinset.mpr h0⟩⟩
    let C_tight : List (LiraLinForm k₁ k₂ p₁ p₂ × Bool) :=
      C_aConv.filter (fun p => decide (p.1.evalDiff (uZ, uR) (uZ, uR) z = 0))
    have hAq_le : ∀ g ∈ C_tight.map (fun p n => ∑ r, (p.1.aR r : ℝ) * qR (n + N₂) r),
        ∀ n, g n ≤ 0 := by
      intro g hg n
      simp only [List.mem_map] at hg
      rcases hg with ⟨p, hp, rfl⟩
      simp only [C_tight, List.mem_filter, decide_eq_true_eq] at hp
      have hlim_j : Tendsto
          (fun j => (∑ r, (p.1.aR r : ℝ) * qR (n + N₂) r) + (∑ r, (p.1.bR r : ℝ) * qR j r))
          atTop (𝓝 ((∑ r, (p.1.aR r : ℝ) * qR (n + N₂) r) + 0)) :=
        (hq_lin p.1.bR).const_add _
      have hle_lim : (∑ r, (p.1.aR r : ℝ) * qR (n + N₂) r) + 0 ≤ 0 := by
        refine le_of_tendsto hlim_j (eventually_atTop.mpr ⟨n + N₂ + 1, fun j hj => ?_⟩)
        have hq := hTight_q p hp.1 hp.2 (n + N₂) j (by omega)
        cases hp2 : p.2 <;> simp only [hp2, Bool.false_eq_true, ↓reduceIte] at hq
        · exact hq
        · exact le_of_lt hq
      linarith
    obtain ⟨σ₃, hσ₃, hAq_sign⟩ := exists_strictMono_lt_or_eq_zero _ hAq_le
    let w0 : Fin k₂ → ℝ := qR (σ₃ 1 + N₂)
    have hw0_ne : w0 ≠ 0 := hN₂ (σ₃ 1 + N₂) (by omega)
    refine hFinish N₁ w0 le_rfl (Or.inr (Or.inr hw0_ne)) ?_
    intro p hpA htight
    have hpT : p ∈ C_tight := List.mem_filter.mpr ⟨hpA, decide_eq_true htight⟩
    have hsign := hAq_sign _ (List.mem_map.mpr ⟨p, hpT, rfl⟩)
    rcases hsign with heq0 | hlt0
    · have ha0 : ∑ r, (p.1.aR r : ℝ) * qR (σ₃ 0 + N₂) r = 0 := heq0 0
      have ha1 : ∑ r, (p.1.aR r : ℝ) * w0 r = 0 := heq0 1
      have h01 : σ₃ 0 + N₂ < σ₃ 1 + N₂ := Nat.add_lt_add_right (hσ₃ Nat.zero_lt_one) N₂
      have hq01 := hTight_q p hpA htight (σ₃ 0 + N₂) (σ₃ 1 + N₂) h01
      rw [ha0, zero_add] at hq01
      cases hp2 : p.2 <;> simp only [hp2, Bool.false_eq_true, ↓reduceIte] at hq01 ⊢
      · exact Or.inr ⟨ha1, hq01⟩
      · exact Or.inr ⟨ha1, hq01⟩
    · have ha1 : ∑ r, (p.1.aR r : ℝ) * w0 r < 0 := hlt0 1
      cases p.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact Or.inl ha1
      · exact Or.inl ha1

/-! ### Main Mixed LIRA, Pure LIA, and Pure LRA Ramsey Quantifier Elimination Theorems -/

/-- **Ramsey Quantifier Elimination for Quantifier-Free Mixed LIRA (`main.tex:141-144, 223-249`)**:
For every quantifier-free mixed LIRA formula `φ(x, y, z)` over `ℤ^{k₁} × ℝ^{k₂}` (with `<`, `≤`,
`=`, and positive-modulus divisibility atoms), `∃^ram x, y : φ(x, y, z)` holds iff the linear-size
existential LIRA formula `elimRamseyLIRA φ` is satisfied at `z`. -/
theorem ramseyExists_lira_iff_elim {k₁ k₂ p₁ p₂ : ℕ} (φ : LiraFormula k₁ k₂ p₁ p₂)
    (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    RamseyExists (fun x y => φ.eval x y z) ↔ evalElimRamseyLIRA φ z := by
  classical
  have hnnf : RamseyExists (fun x y => φ.eval x y z) ↔
      RamseyExists (fun x y => φ.toNNF.eval x y z) := by
    simp only [ramseyExists_iff, φ.toNNF_eval_iff]
  rw [hnnf, evalElimRamseyLIRA_iff]
  let nnf := φ.toNNF
  let atoms := nnf.atoms
  constructor
  · intro hram
    obtain ⟨a, ha, hcl⟩ := ramseyExists_iff.mp hram
    let col : ℕ → ℕ → (Fin atoms.length → Bool) := fun i j idx =>
      decide ((atoms.get idx).eval (a i) (a j) z)
    obtain ⟨profile, σ, hσ, hmono⟩ := exists_monochromatic_strictMono col
    let S : List (LiraAtom k₁ k₂ p₁ p₂) :=
      (List.finRange atoms.length).filterMap fun idx =>
        if profile idx then some (atoms.get idx) else none
    have hS_sub : ∀ b ∈ S, b ∈ atoms := by
      intro b hb
      simp only [S, List.mem_filterMap, List.mem_finRange, true_and] at hb
      rcases hb with ⟨idx, hidx⟩
      split_ifs at hidx with h
      injection hidx with heq
      rw [← heq]
      exact List.get_mem _ _
    have hS_mod : ∀ b ∈ S, b.modulus.1 ∣ nnf.lcmModulus.1 :=
      fun b hb => nnf.modulus_dvd_lcmModulus (hS_sub b hb)
    have hS_cl : RamseyExists (fun x y => ∀ b ∈ S, b.eval x y z) := by
      rw [ramseyExists_iff]
      refine ⟨a ∘ σ, ha.comp hσ.injective, fun i j hij b hb => ?_⟩
      simp only [S, List.mem_filterMap, List.mem_finRange, true_and] at hb
      rcases hb with ⟨idx, hidx⟩
      split_ifs at hidx with hprof
      injection hidx with heq
      rw [← heq]
      have hcol := congr_fun (hmono i j hij) idx
      simp only [col, hprof, decide_eq_true_eq] at hcol
      exact hcol
    obtain ⟨uZ, wInfZ, uR, wInfR, w0, hdir, hdiv, helim⟩ :=
      lira_cube_forward S nnf.lcmModulus hS_mod z hS_cl
    refine ⟨uZ, wInfZ, uR, wInfR, w0, hdir, hdiv, ?_⟩
    rw [nnf.eval_elimBody_iff_evalRel]
    have h01 : nnf.eval (a (σ 0)) (a (σ 1)) z := hcl _ _ (hσ Nat.zero_lt_one)
    rw [nnf.eval_eq_evalRel] at h01
    refine nnf.evalRel_mono (fun b hb htrue => ?_) h01
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hb
    have hprof : profile idx = true := by
      have hcol := congr_fun (hmono 0 1 Nat.zero_lt_one) idx
      by_cases hp : profile idx
      · exact hp
      · simp only [col, hp, decide_eq_false_iff_not] at hcol
        exact absurd htrue hcol
    have hmemS : atoms.get idx ∈ S :=
      List.mem_filterMap.mpr ⟨idx, List.mem_finRange idx, by simp [hprof]⟩
    exact helim _ hmemS
  · rintro ⟨uZ, wInfZ, uR, wInfR, w0, hdir, hdiv, hbody⟩
    let vZ := Sum.elim (Sum.elim uZ wInfZ) z.1
    let vR := Sum.elim (Sum.elim (Sum.elim uR wInfR) w0) z.2
    let S : List (LiraAtom k₁ k₂ p₁ p₂) :=
      atoms.filter (fun b => decide (b.elim.eval vZ vR))
    have hS_mod : ∀ b ∈ S, b.modulus.1 ∣ nnf.lcmModulus.1 :=
      fun b hb => nnf.modulus_dvd_lcmModulus (List.mem_filter.mp hb).1
    have hS_elim : ∀ b ∈ S, b.elim.eval vZ vR :=
      fun b hb => of_decide_eq_true (List.mem_filter.mp hb).2
    have hRamS :=
      lira_cube_backward S nnf.lcmModulus hS_mod uZ wInfZ uR wInfR w0 z hdir hdiv hS_elim
    rw [nnf.eval_elimBody_iff_evalRel] at hbody
    refine hRamS.mono fun x y hxy => ?_
    rw [nnf.eval_eq_evalRel]
    exact nnf.evalRel_mono (fun b hb hbe =>
      hxy b (List.mem_filter.mpr ⟨hb, decide_eq_true hbe⟩)) hbody

/-- **Pure LIA Ramsey Quantifier Elimination Corollary** (`k₂ = 0`, `p₂ = 0`):
specialization of `ramseyExists_lira_iff_elim` to integer vectors `Fin k₁ → ℤ`. -/
theorem ramseyExists_lia_iff_elim {k₁ p₁ : ℕ} (φ : LiraFormula k₁ 0 p₁ 0) (zZ : Fin p₁ → ℤ) :
    RamseyExists (fun xZ yZ : Fin k₁ → ℤ =>
      φ.eval (xZ, Fin.elim0) (yZ, Fin.elim0) (zZ, Fin.elim0)) ↔
    evalElimRamseyLIRA φ (zZ, Fin.elim0) := by
  have heq : RamseyExists (fun xZ yZ : Fin k₁ → ℤ =>
      φ.eval (xZ, Fin.elim0) (yZ, Fin.elim0) (zZ, Fin.elim0)) ↔
      RamseyExists (fun x y => φ.eval x y (zZ, Fin.elim0)) := by
    simp only [ramseyExists_iff]
    constructor
    · rintro ⟨a, ha, hcl⟩
      refine ⟨fun n => (a n, Fin.elim0), fun i j h => ha (congr_arg Prod.fst h), hcl⟩
    · rintro ⟨a, ha, hcl⟩
      refine ⟨fun n => (a n).1, ?_, fun i j hij => ?_⟩
      · intro i j h
        apply ha
        exact Prod.ext h (Subsingleton.elim _ _)
      · have he : ∀ n, ((a n).1, (Fin.elim0 : Fin 0 → ℝ)) = a n := fun n =>
          Prod.ext rfl (Subsingleton.elim _ _)
        simpa only [he] using hcl i j hij
  rw [heq]
  exact ramseyExists_lira_iff_elim φ (zZ, Fin.elim0)

/-- **Pure LRA Ramsey Quantifier Elimination Corollary** (`k₁ = 0`, `p₁ = 0`):
specialization of `ramseyExists_lira_iff_elim` to real vectors `Fin k₂ → ℝ`. -/
theorem ramseyExists_lra_iff_elim {k₂ p₂ : ℕ} (φ : LiraFormula 0 k₂ 0 p₂) (zR : Fin p₂ → ℝ) :
    RamseyExists (fun xR yR : Fin k₂ → ℝ =>
      φ.eval (Fin.elim0, xR) (Fin.elim0, yR) (Fin.elim0, zR)) ↔
    evalElimRamseyLIRA φ (Fin.elim0, zR) := by
  have heq : RamseyExists (fun xR yR : Fin k₂ → ℝ =>
      φ.eval (Fin.elim0, xR) (Fin.elim0, yR) (Fin.elim0, zR)) ↔
      RamseyExists (fun x y => φ.eval x y (Fin.elim0, zR)) := by
    simp only [ramseyExists_iff]
    constructor
    · rintro ⟨a, ha, hcl⟩
      refine ⟨fun n => (Fin.elim0, a n), fun i j h => ha (congr_arg Prod.snd h), hcl⟩
    · rintro ⟨a, ha, hcl⟩
      refine ⟨fun n => (a n).2, ?_, fun i j hij => ?_⟩
      · intro i j h
        apply ha
        exact Prod.ext (Subsingleton.elim _ _) h
      · have he : ∀ n, ((Fin.elim0 : Fin 0 → ℤ), (a n).2) = a n := fun n =>
          Prod.ext (Subsingleton.elim _ _) rfl
        simpa only [he] using hcl i j hij
  rw [heq]
  exact ramseyExists_lira_iff_elim φ (Fin.elim0, zR)

/-! ### Section 2.2 Worked LIA Example (`main.tex:231-238`) -/

/-- Worked LIA example relation from Section 2.2 (`main.tex:232`):
`φ(x, y, z) := y₁ > x₁ ∧ x₁ + x₂ < z` on `ℤ² × ℤ² × ℤ`. -/
def section22Example (x y : Fin 2 → ℤ) (z : ℤ) : Prop :=
  y 0 > x 0 ∧ x 0 + x 1 < z

/-- **Section 2.2 Worked Example — Arithmetic Progression Equivalence (`main.tex:234-236`)**:
`∃^ram x, y : y₁ > x₁ ∧ x₁ + x₂ < z` holds iff there exist `a, b ∈ ℤ²` whose arithmetic
progression `a + n • b` satisfies `a₁ + a₂ < z`, `b₁ > 0`, `b₁ + b₂ ≤ 0` and forms an infinite
clique for `section22Example`. -/
theorem section2_2_example_iff_arithProg (z : ℤ) :
    RamseyExists (fun x y => section22Example x y z) ↔
      ∃ a b : Fin 2 → ℤ,
        a 0 + a 1 < z ∧ b 0 > 0 ∧ b 0 + b 1 ≤ 0 ∧
        Function.Injective (fun n : ℕ => a + (n : ℤ) • b) ∧
        ∀ i j : ℕ, i < j →
          section22Example (a + (i : ℤ) • b) (a + (j : ℤ) • b) z := by
  constructor
  · intro _
    refine ⟨![0, z - 1], ![1, -1], by simp, by simp, by simp, ?_, ?_⟩
    · intro i j h
      have h0 : (0 : ℤ) + (i : ℤ) * 1 = 0 + (j : ℤ) * 1 := congr_fun h 0
      omega
    · intro i j hij
      simp only [section22Example, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
  · rintro ⟨a, b, -, -, -, hinj, hcl⟩
    exact ramseyExists_iff.mpr ⟨fun n => a + (n : ℤ) • b, hinj, hcl⟩

/-- **Section 2.2 Worked Example — Existential LIA Elimination (`main.tex:234-238`)**:
`∃^ram x, y : y₁ > x₁ ∧ x₁ + x₂ < z` is equivalent to
`∃ x, y ∈ ℤ² : x₁ + x₂ < z ∧ y₁ > 0 ∧ y₁ + y₂ ≤ 0`. -/
theorem section2_2_example_iff_existsLia (z : ℤ) :
    RamseyExists (fun x y => section22Example x y z) ↔
      ∃ x y : Fin 2 → ℤ, x 0 + x 1 < z ∧ y 0 > 0 ∧ y 0 + y 1 ≤ 0 := by
  rw [section2_2_example_iff_arithProg]
  constructor
  · rintro ⟨a, b, h1, h2, h3, -, -⟩
    exact ⟨a, b, h1, h2, h3⟩
  · rintro ⟨a, b, h1, h2, h3⟩
    refine ⟨a, b, h1, h2, h3, ?_, ?_⟩
    · intro i j hij
      have h0 : a 0 + (i : ℤ) * b 0 = a 0 + (j : ℤ) * b 0 := congr_fun hij 0
      have hmul : (i : ℤ) * b 0 = (j : ℤ) * b 0 := add_left_cancel h0
      have heq : (i : ℤ) = (j : ℤ) := mul_right_cancel₀ (ne_of_gt h2) hmul
      exact Int.ofNat.inj heq
    · intro i j hij
      simp only [section22Example, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor
      · nlinarith
      · nlinarith

end Papers.arxiv_2511_05323
