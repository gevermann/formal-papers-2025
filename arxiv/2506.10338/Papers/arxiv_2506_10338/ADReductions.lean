module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangsu Lee, "Adaptive Chosen-Ciphertext
   Security of Distributed Broadcast Encryption", arXiv:2506.10338,
   https://arxiv.org/abs/2506.10338. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10338.ADHybrids
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Adaptive Gentry–Waters SS-CCA Reduction and Eager-Key Definitions (Section 5.2)

This module defines the explicit semi-static CCA adversary `adSSSimExp` (`B₁` in Lemmas 5.2 and
5.3 of Kwangsu Lee, *Adaptive Chosen-Ciphertext Security of Distributed Broadcast Encryption*,
`arXiv:2506.10338`), proves Phase-1 query-count preservation (`adSSSimExp_phase1_isQueryBounded`),
and introduces the sampling/splitting helpers and fixed-key eager games used in `ADSimEager` and
`ADSecurity`.

## Main definitions

- `Papers.arxiv_2506_10338.runADInSS`: stateful oracle interpreter embedding `AD-CCA` oracle
  programs into `SS-CCA` oracle programs.
- `Papers.arxiv_2506_10338.adSSSimExp`: explicit black-box `SS-CCA` adversary for Lemmas 5.2
  (`branch = false`) and 5.3 (`branch = true`).
- `Papers.arxiv_2506_10338.adRealEagerExp`, `adSimEagerExp`: fixed-key formulations of `G_j'`
  and `ssCcaWorld (adSSSimExp ...)` used in the `(u, z)` coupling proof of `ADSecurity`.

## Main results

- `Papers.arxiv_2506_10338.adSSSimExp_phase1_isQueryBounded`: `adSSSimExp` makes at most `q₁`
  Phase-1 `SS-CCA` decryption queries whenever `A.phase1` makes at most `q₁` queries.
- `Papers.arxiv_2506_10338.uniformOfFintype_fun_split`: single-coordinate splitting of a uniform
  Boolean vector `Fin L → Bool`.
-/

public section

namespace Papers.arxiv_2506_10338

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Finite-Product Sampling and Splitting Helpers -/

section SamplingHelpers

/-- Sample independent values from `d j` for `j ∈ T` and `none` outside `T`. -/
@[expose] def sampleFinset {L : ℕ} {α : Type} (T : Finset (Fin L)) (d : Fin L → ProbComp α) :
    ProbComp (Fin L → Option α) :=
  sampleFin L fun j ↦ if j ∈ T then some <$> d j else pure none

/-- Every function in the support of `sampleFinset T d` returns `none` outside `T`. -/
theorem sampleFinset_support_none {L : ℕ} {α : Type} (T : Finset (Fin L))
    (d : Fin L → ProbComp α) (f : Fin L → Option α)
    (hf : f ∈ (ProbComp.eval (sampleFinset T d)).support) (k : Fin L) (hk : k ∉ T) :
    f k = none := by
  induction L with
  | zero => exact k.elim0
  | succ n ih =>
    simp only [sampleFinset, eval_sampleFin_succ,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hf
    obtain ⟨h, hh, t, ht, rfl⟩ := hf
    cases k using Fin.cases with
    | zero =>
      simp only [hk, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hh
      simpa using hh
    | succ k' =>
      let T' : Finset (Fin n) := Finset.univ.filter fun x ↦ x.succ ∈ T
      have hsub : (fun x : Fin n ↦ if x.succ ∈ T then some <$> d x.succ else pure none) =
          (fun x : Fin n ↦ if x ∈ T' then some <$> d x.succ else pure none) := by
        funext x; simp [T']
      have ht' : t ∈ (ProbComp.eval (sampleFinset T' (fun x ↦ d x.succ))).support := by
        simpa [sampleFinset, hsub] using ht
      have hk' : k' ∉ T' := by simpa [T'] using hk
      simpa using ih T' (fun x ↦ d x.succ) t ht' k' hk'

/-- Every function in the support of `sampleFinset T d` returns `some x` with `x ∈ (d k).support`
for every `k ∈ T`. -/
theorem sampleFinset_support_some {L : ℕ} {α : Type} (T : Finset (Fin L))
    (d : Fin L → ProbComp α) (f : Fin L → Option α)
    (hf : f ∈ (ProbComp.eval (sampleFinset T d)).support) (k : Fin L) (hk : k ∈ T) :
    ∃ x ∈ (ProbComp.eval (d k)).support, f k = some x := by
  induction L with
  | zero => exact k.elim0
  | succ n ih =>
    simp only [sampleFinset, eval_sampleFin_succ,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hf
    obtain ⟨h, hh, t, ht, rfl⟩ := hf
    cases k using Fin.cases with
    | zero =>
      simp only [hk, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff] at hh
      obtain ⟨x, hx, rfl⟩ := hh
      exact ⟨x, hx, rfl⟩
    | succ k' =>
      let T' : Finset (Fin n) := Finset.univ.filter fun x ↦ x.succ ∈ T
      have hsub : (fun x : Fin n ↦ if x.succ ∈ T then some <$> d x.succ else pure none) =
          (fun x : Fin n ↦ if x ∈ T' then some <$> d x.succ else pure none) := by
        funext x; simp [T']
      have ht' : t ∈ (ProbComp.eval (sampleFinset T' (fun x ↦ d x.succ))).support := by
        simpa [sampleFinset, hsub] using ht
      have hk' : k' ∈ T' := by simpa [T'] using hk
      simpa using ih T' (fun x ↦ d x.succ) t ht' k' hk'

/-- Every function in the support of `sampleFin L d` has `f k ∈ (d k).support` for all `k`. -/
theorem sampleFin_support_apply {L : ℕ} {α : Type} (d : Fin L → ProbComp α) (f : Fin L → α)
    (hf : f ∈ (ProbComp.eval (sampleFin L d)).support) (k : Fin L) :
    f k ∈ (ProbComp.eval (d k)).support := by
  induction L with
  | zero => exact k.elim0
  | succ n ih =>
    simp only [eval_sampleFin_succ, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hf
    obtain ⟨h, hh, t, ht, rfl⟩ := hf
    cases k using Fin.cases with
    | zero => simpa using hh
    | succ k' => simpa using ih (fun x ↦ d x.succ) t ht k'

/-- Splitting one element `i ∉ T` out of `sampleFinset (insert i T) d`. -/
theorem eval_sampleFinset_insert {L : ℕ} {α : Type} (T : Finset (Fin L)) (i : Fin L)
    (hi : i ∉ T) (d : Fin L → ProbComp α) :
    ProbComp.eval (sampleFinset (insert i T) d) =
      (ProbComp.eval (d i)).bind fun x ↦
        (ProbComp.eval (sampleFinset T d)).map fun f ↦ updateFin f i (some x) := by
  induction L with
  | zero => exact i.elim0
  | succ n ih =>
    let T' : Finset (Fin n) := Finset.univ.filter fun j ↦ j.succ ∈ T
    have hT' : ∀ j : Fin n, j ∈ T' ↔ j.succ ∈ T := fun j ↦ by simp [T']
    cases i using Fin.cases with
    | zero =>
      simp only [sampleFinset, eval_sampleFin_succ, Finset.mem_insert_self, ↓reduceIte, hi,
        ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind, PMF.bind_map,
        PMF.pure_bind, PMF.pure_map]
      have hsub : (fun j : Fin n ↦
            if j.succ ∈ insert (0 : Fin (n + 1)) T then some <$> d j.succ else pure none) =
          (fun j : Fin n ↦ if j.succ ∈ T then some <$> d j.succ else pure none) := by
        funext j
        have hne : j.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero j
        simp [Finset.mem_insert, hne]
      rw [hsub]
      refine congrArg (PMF.bind _) (funext fun x ↦ ?_)
      refine congrArg (PMF.bind _) (funext fun tail ↦ ?_)
      congr 1; funext j
      cases j using Fin.cases <;> simp [Fin.succ_ne_zero]
    | succ i' =>
      have hi' : i' ∉ T' := by simpa [hT'] using hi
      have h0 : (0 : Fin (n + 1)) ∈ insert i'.succ T ↔ (0 : Fin (n + 1)) ∈ T := by
        simp [Finset.mem_insert, (Fin.succ_ne_zero i').symm]
      have hsub1 : (fun j : Fin n ↦
            if j.succ ∈ insert i'.succ T then some <$> d j.succ else pure none) =
          (fun j : Fin n ↦ if j ∈ insert i' T' then some <$> d j.succ else pure none) := by
        funext j; simp [Finset.mem_insert, hT']
      have hsub2 : (fun j : Fin n ↦ if j.succ ∈ T then some <$> d j.succ else pure none) =
          (fun j : Fin n ↦ if j ∈ T' then some <$> d j.succ else pure none) := by
        funext j; simp [hT']
      simp only [sampleFinset, eval_sampleFin_succ, h0, hsub1, hsub2, PMF.map_bind, PMF.pure_map]
      have hrec := ih T' i' hi' (fun j ↦ d j.succ)
      simp only [sampleFinset] at hrec
      rw [hrec]
      simp only [PMF.bind_bind, PMF.bind_map]
      rw [PMF.bind_comm _ (ProbComp.eval (d i'.succ))]
      refine congrArg (PMF.bind _) (funext fun x ↦ ?_)
      refine congrArg (PMF.bind _) (funext fun head ↦ ?_)
      refine congrArg (PMF.bind _) (funext fun tail ↦ ?_)
      dsimp only [Function.comp_def]
      congr 1; funext j
      cases j using Fin.cases with
      | zero => simp [(Fin.succ_ne_zero i').symm]
      | succ j' =>
        by_cases hj : j' = i'
        · subst hj; simp
        · simp [hj]

/-- Splitting an element `i ∈ T` out of `sampleFinset T d`. -/
theorem eval_sampleFinset_erase {L : ℕ} {α : Type} (T : Finset (Fin L)) (i : Fin L) (hi : i ∈ T)
    (d : Fin L → ProbComp α) :
    ProbComp.eval (sampleFinset T d) =
      (ProbComp.eval (d i)).bind fun x ↦
        (ProbComp.eval (sampleFinset (T.erase i) d)).map fun f ↦ updateFin f i (some x) := by
  have heq := eval_sampleFinset_insert (T.erase i) i (Finset.notMem_erase i T) d
  rwa [Finset.insert_erase hi] at heq

/-- `sampleFinset Finset.univ d` equals `(some ∘ ·)` applied to `sampleFin L d`. -/
theorem eval_sampleFinset_univ {L : ℕ} {α : Type} (d : Fin L → ProbComp α) :
    ProbComp.eval (sampleFinset (L := L) Finset.univ d) =
      (ProbComp.eval (sampleFin L d)).map (fun f j ↦ some (f j)) := by
  induction L with
  | zero =>
    simp only [sampleFinset, eval_sampleFin_zero, PMF.pure_map]
    congr 1; funext j; exact j.elim0
  | succ n ih =>
    simp only [sampleFinset, eval_sampleFin_succ, Finset.mem_univ, ↓reduceIte,
      ProbComp.eval_map, PMF.map_bind, PMF.bind_map, PMF.pure_map]
    have hrec := ih (fun j ↦ d j.succ)
    simp only [sampleFinset, Finset.mem_univ, ↓reduceIte] at hrec
    refine congrArg (PMF.bind _) (funext fun x ↦ ?_)
    dsimp only [Function.comp_def]
    rw [hrec, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun tail ↦ ?_)
    dsimp only [Function.comp_def]
    congr 1; funext j; cases j using Fin.cases <;> rfl

/-- Splitting a single coordinate `i` out of a uniform Boolean vector `Fin L → Bool`. -/
theorem uniformOfFintype_fun_split {L : ℕ} {β : Type} (i : Fin L)
    (f : (Fin L → Bool) → PMF β) :
    (PMF.uniformOfFintype (Fin L → Bool)).bind f =
      (PMF.uniformOfFintype Bool).bind fun bi ↦
        (PMF.uniformOfFintype (Fin L → Bool)).bind fun v ↦ f (updateFin v i bi) := by
  have hpi : ∀ (g : (Fin L → Bool) → PMF β),
      (PMF.uniformOfFintype (Fin L → Bool)).bind g =
        (PMF.uniformOfFintype Bool).bind fun bi ↦
          (PMF.uniformOfFintype ({j : Fin L // j ≠ i} → Bool)).bind fun rest ↦
            g ((Equiv.piSplitAt i (fun _ : Fin L ↦ Bool)).symm (bi, rest)) := by
    intro g
    have hmap := Probability.PMF.uniformOfFintype_map_equiv
      (Equiv.piSplitAt i (fun _ : Fin L ↦ Bool)).symm
    rw [← hmap, PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
  rw [hpi f]
  refine congrArg (PMF.bind _) (funext fun bi ↦ ?_)
  rw [hpi (fun v ↦ f (updateFin v i bi))]
  have hupd : ∀ (b0 : Bool) (rest : {j : Fin L // j ≠ i} → Bool),
      updateFin ((Equiv.piSplitAt i (fun _ : Fin L ↦ Bool)).symm (b0, rest)) i bi =
        (Equiv.piSplitAt i (fun _ : Fin L ↦ Bool)).symm (bi, rest) := by
    intro b0 rest
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, Equiv.piSplitAt_symm_apply]
  simp_rw [hupd]
  exact (PMF.bind_const _ _).symm

/-- Pairing two independent `sampleFin L` runs into one `sampleFin L` of pairs. -/
theorem eval_sampleFin_prod {L : ℕ} {α β : Type} (f : Fin L → ProbComp α)
    (g : Fin L → ProbComp β) :
    (ProbComp.eval (sampleFin L f)).bind (fun a ↦
      (ProbComp.eval (sampleFin L g)).map fun b ↦ (a, b)) =
    (ProbComp.eval (sampleFin L fun i ↦ do let x ← f i; let y ← g i; return (x, y))).map
      (fun ab ↦ (fun i ↦ (ab i).1, fun i ↦ (ab i).2)) := by
  induction L with
  | zero =>
    simp only [eval_sampleFin_zero, PMF.pure_bind, PMF.pure_map]
    congr 1; ext j <;> exact j.elim0
  | succ n ih =>
    simp only [eval_sampleFin_succ, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    refine congrArg (PMF.bind _) (funext fun x0 ↦ ?_)
    rw [PMF.bind_comm (ProbComp.eval (sampleFin n fun j ↦ f j.succ)) (ProbComp.eval (g 0))]
    refine congrArg (PMF.bind _) (funext fun y0 ↦ ?_)
    have hrec := ih (fun j ↦ f j.succ) (fun j ↦ g j.succ)
    have hstep :
        ((ProbComp.eval (sampleFin n fun j ↦ f j.succ)).bind fun xt ↦
          (ProbComp.eval (sampleFin n fun j ↦ g j.succ)).bind fun yt ↦
            PMF.pure (Fin.cons x0 xt, Fin.cons y0 yt)) =
        ((ProbComp.eval (sampleFin n fun j ↦ f j.succ)).bind fun xt ↦
          (ProbComp.eval (sampleFin n fun j ↦ g j.succ)).map fun yt ↦ (xt, yt)).map
            fun p ↦ (Fin.cons (α := fun _ ↦ α) x0 p.1, Fin.cons (α := fun _ ↦ β) y0 p.2) := by
      simp [PMF.map]
    rw [hstep, hrec, PMF.map_comp]
    refine congrArg (fun h ↦ PMF.map h _) (funext fun abt ↦ ?_)
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · cases j using Fin.cases <;> rfl
    · cases j using Fin.cases <;> rfl

/-- Regrouping a length-`2 * L` `sampleFin` into `L` paired `(slotIdx i false, slotIdx i true)`
samples. -/
theorem eval_sampleFin_two_mul {L : ℕ} {α : Type} (g : Fin (2 * L) → ProbComp α) :
    ProbComp.eval (sampleFin (2 * L) g) =
      (ProbComp.eval (sampleFin L fun i ↦ do
        let a0 ← g (slotIdx i false)
        let a1 ← g (slotIdx i true)
        return (a0, a1))).map (fun pair k ↦
          if k.val % 2 = 0 then (pair ⟨k.val / 2, by omega⟩).2
          else (pair ⟨k.val / 2, by omega⟩).1) := by
  induction L with
  | zero =>
    simp only [Nat.mul_zero, eval_sampleFin_zero, PMF.pure_map]
    congr 1; funext k; exact k.elim0
  | succ n ih =>
    change ProbComp.eval (sampleFin (2 * n + 2) g) = _
    simp only [eval_sampleFin_succ, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    have hg0 : g (0 : Fin (2 * n + 2)) = g (slotIdx (0 : Fin (n + 1)) true) :=
      congrArg g (Fin.ext rfl)
    have hg1 : g ((0 : Fin (2 * n + 1)).succ) = g (slotIdx (0 : Fin (n + 1)) false) :=
      congrArg g (Fin.ext rfl)
    rw [hg0, hg1, PMF.bind_comm (ProbComp.eval (g (slotIdx 0 true)))
      (ProbComp.eval (g (slotIdx 0 false)))]
    refine congrArg (PMF.bind _) (funext fun a0 ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun a1 ↦ ?_)
    have hrec := ih (fun k : Fin (2 * n) ↦ g k.succ.succ)
    have hslot : (fun i : Fin n ↦ do
          let x ← g (slotIdx i false).succ.succ
          let y ← g (slotIdx i true).succ.succ
          return (x, y)) =
        (fun i : Fin n ↦ do
          let x ← g (slotIdx i.succ false)
          let y ← g (slotIdx i.succ true)
          return (x, y)) := by
      funext i
      have hf : (slotIdx i false).succ.succ = slotIdx i.succ false :=
        Fin.ext (by simp; omega)
      have ht : (slotIdx i true).succ.succ = slotIdx i.succ true :=
        Fin.ext (by simp; omega)
      rw [hf, ht]
    rw [hrec, hslot, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun tail ↦ ?_)
    dsimp only [Function.comp_def]
    congr 1; funext k
    cases k using Fin.cases with
    | zero => simp
    | succ k1 =>
      cases k1 using Fin.cases with
      | zero =>
        simp only [Fin.cons_succ, Fin.cons_zero, Fin.val_succ, Fin.val_zero, zero_add]
        have hmod1 : (1 : ℕ) % 2 = 1 := rfl
        have hdiv1 : (⟨1 / 2, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
        simp [hmod1, hdiv1]
      | succ k2 =>
        have hmod : (k2.val + 2) % 2 = k2.val % 2 := by omega
        have hdiv : (⟨(k2.val + 2) / 2, by omega⟩ : Fin (n + 1)) =
            (⟨k2.val / 2, by omega⟩ : Fin n).succ := Fin.ext (by dsimp; omega)
        simp only [Fin.cons_succ, Fin.val_succ, hmod, hdiv]

/-- `sampleFin L (fun _ ↦ $ᵗ Bool)` equals `PMF.uniformOfFintype (Fin L → Bool)`. -/
theorem eval_sampleFin_uniform_bool {L : ℕ} :
    ProbComp.eval (sampleFin L (fun _ : Fin L ↦ ($ᵗ Bool : ProbComp Bool))) =
      PMF.uniformOfFintype (Fin L → Bool) := by
  induction L with
  | zero =>
    ext f
    simp only [eval_sampleFin_zero, PMF.pure_apply, PMF.uniformOfFintype_apply,
      Fintype.card_eq_one_iff.mpr ⟨Fin.elim0, fun g ↦ funext fun i ↦ i.elim0⟩, Nat.cast_one,
      inv_one]
    have hf : f = Fin.elim0 := funext fun i ↦ i.elim0
    simp [hf]
  | succ n ih =>
    simp only [eval_sampleFin_succ, ProbComp.eval_uniform, ih]
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) := {
      toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun f ↦ (f 0, fun j ↦ f j.succ)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ funext fun j ↦ by cases j using Fin.cases <;> rfl
    }
    have hmap :
        ((PMF.uniformOfFintype Bool).bind fun a ↦
          (PMF.uniformOfFintype (Fin n → Bool)).bind fun a_1 ↦ PMF.pure (Fin.cons a a_1)) =
        (PMF.uniformOfFintype (Bool × (Fin n → Bool))).map e := by
      rw [← Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun h ↦ ?_)
      rw [PMF.map_comp]
      simp only [PMF.map, Function.comp_def]
      rfl
    rw [hmap]
    exact Probability.PMF.uniformOfFintype_map_equiv e

end SamplingHelpers

/-! ### Nested Oracle Interpreter `runADInSS` -/

section NestedOracle

variable {Q₁ Q₂ σ α : Type} {spec₁ : OracleSpec Q₁} {spec₂ : OracleSpec Q₂}

/-- Interpret a `ProbOracleComp spec₁` using a stateful handler in `ProbOracleComp spec₂`. -/
@[expose] noncomputable def runADInSS (prog : ProbOracleComp spec₁ α)
    (handler : (q : Q₁) → StateT σ (ProbOracleComp spec₂) (spec₁ q)) :
    StateT σ (ProbOracleComp spec₂) α :=
  OracleComp.interpret
    (fun q ↦ match q with
      | Sum.inl n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))
      | Sum.inr q => handler q)
    prog

private theorem runADInSS_step_inl (n : ℕ) (cont : Fin (n + 1) → ProbOracleComp spec₁ α)
    (handler : (q : Q₁) → StateT σ (ProbOracleComp spec₂) (spec₁ q)) (s : σ) :
    (runADInSS (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) handler).run s =
      ProbOracleComp.sample (ProbComp.unifFin n) >>= fun x ↦
        (runADInSS (cont x) handler).run s := by
  rw [PFunctor.FreeM.bind_eq_bind, runADInSS, OracleComp.interpret_bind]
  have hq : OracleComp.interpret
      (fun q ↦ match q with
        | Sum.inl m => StateT.lift (σ := σ) (ProbOracleComp.sample (ProbComp.unifFin m))
        | Sum.inr q => handler q)
      (OracleComp.query (Sum.inl n) : ProbOracleComp spec₁ _) =
      StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)) := by
    rw [OracleComp.interpret_query]
  rw [hq, StateT.run_bind]
  simp [runADInSS]

private theorem runADInSS_step_inr (q : Q₁) (cont : spec₁ q → ProbOracleComp spec₁ α)
    (handler : (q : Q₁) → StateT σ (ProbOracleComp spec₂) (spec₁ q)) (s : σ) :
    (runADInSS (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont) handler).run s =
      (handler q).run s >>= fun p ↦ (runADInSS (cont p.1) handler).run p.2 := by
  rw [PFunctor.FreeM.bind_eq_bind, runADInSS, OracleComp.interpret_bind]
  have hq : OracleComp.interpret
      (fun q ↦ match q with
        | Sum.inl m => StateT.lift (σ := σ) (ProbOracleComp.sample (ProbComp.unifFin m))
        | Sum.inr q => handler q)
      (OracleComp.query (Sum.inr q) : ProbOracleComp spec₁ _) = handler q := by
    rw [OracleComp.interpret_query]
  rw [hq, StateT.run_bind]
  rfl

/-- Running `runADInSS prog handler` against an outer memoryless oracle `O₂` collapses to
`prog.runState` against the composed `ProbComp` handler. -/
theorem run_runADInSS (prog : ProbOracleComp spec₁ α)
    (handler : (q : Q₁) → StateT σ (ProbOracleComp spec₂) (spec₁ q))
    (O₂ : (q : Q₂) → ProbComp (spec₂ q)) (st₀ : σ) :
    ((runADInSS prog handler).run st₀).run O₂ =
      (prog.runState (fun q st ↦ ((handler q).run st).run O₂)).run st₀ := by
  induction prog using OracleComp.induction generalizing st₀ with
  | pure a =>
    simp [runADInSS, ProbOracleComp.runState, ProbOracleComp.run]
  | query_bind q cont ih =>
    rcases q with n | q
    · rw [runADInSS_step_inl, ProbOracleComp.run_bind, ProbOracleComp.run_sample]
      have hR : (ProbOracleComp.runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont)
          (fun q st ↦ ((handler q).run st).run O₂)).run st₀ =
          ProbComp.unifFin n >>= fun x ↦
            (ProbOracleComp.runState (cont x)
              (fun q st ↦ ((handler q).run st).run O₂)).run st₀ := by
        rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runState_bind]
        have hq : ProbOracleComp.runState (OracleComp.query (Sum.inl n) : ProbOracleComp spec₁ _)
            (fun q st ↦ ((handler q).run st).run O₂) = StateT.lift (ProbComp.unifFin n) := by
          rw [ProbOracleComp.runState, OracleComp.interpret_query]
        rw [hq]; simp [StateT.run_bind]
      rw [hR]
      congr 1; funext x; exact ih x st₀
    · rw [runADInSS_step_inr, ProbOracleComp.run_bind]
      have hR : (ProbOracleComp.runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont)
          (fun q st ↦ ((handler q).run st).run O₂)).run st₀ =
          ((handler q).run st₀).run O₂ >>= fun p ↦
            (ProbOracleComp.runState (cont p.1)
              (fun q st ↦ ((handler q).run st).run O₂)).run p.2 := by
        rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runState_bind]
        have hq : ProbOracleComp.runState (OracleComp.query (Sum.inr q) : ProbOracleComp spec₁ _)
            (fun q st ↦ ((handler q).run st).run O₂) =
            (fun st ↦ ((handler q).run st).run O₂) := by
          rw [ProbOracleComp.runState, OracleComp.interpret_query]
        rw [hq, StateT.run_bind]
        rfl
      rw [hR]
      congr 1; funext p; exact ih p.1 p.2

/-- If `prog` makes at most `q₁` queries and each handler call makes at most 1 outer query,
`((runADInSS prog handler).run st₀)` makes at most `q₁` outer queries. -/
theorem isQueryBounded_runADInSS {prog : ProbOracleComp spec₁ α} {q₁ : ℕ}
    (hq₁ : prog.IsQueryBounded q₁)
    (handler : (q : Q₁) → StateT σ (ProbOracleComp spec₂) (spec₁ q))
    (hstep : ∀ q st, ((handler q).run st).IsQueryBounded 1) (st₀ : σ) :
    ((runADInSS prog handler).run st₀).IsQueryBounded q₁ := by
  induction hq₁ generalizing st₀ with
  | pure a n =>
    simpa [runADInSS] using OracleComp.IsCostBounded.pure (a, st₀) n
  | liftBind q cont n _ ih =>
    rcases q with m | q
    · rw [← PFunctor.FreeM.bind_eq_bind, runADInSS_step_inl]
      have hs : (ProbOracleComp.sample (spec := spec₂) (ProbComp.unifFin m)).IsQueryBounded 0 :=
        ProbOracleComp.isCostBounded_sample (fun _ ↦ 1) (ProbComp.unifFin m)
      have hb := hs.bind (fun x ↦ ih x st₀)
      simpa using hb
    · rw [← PFunctor.FreeM.bind_eq_bind, runADInSS_step_inr]
      have hb := (hstep q st₀).bind (fun p ↦ ih p.1 p.2)
      simpa [Nat.add_comm] using hb

end NestedOracle

/-! ### Explicit Adaptive-to-Semi-Static Reduction `adSSSimExp` (Lemmas 5.2 and 5.3) -/

section ADSimulator

variable {L : ℕ} {PP USK_SS UPK_SS CH_SS K_SS CK CT_SKE VK SK_OTS Sig AU σ : Type}

/-- Target slot bit for user `j` under `branch`: `z j` for Lemma 5.2 (`branch = false`) and
`!(z j)` for Lemma 5.3 (`branch = true`). -/
@[expose] def adTargetBit (branch : Bool) (z : Fin L → Bool) (j : Fin L) : Bool :=
  if branch then !(z j) else z j

/-- `adTargetBit` when `branch = false`. -/
@[simp] theorem adTargetBit_false (z : Fin L → Bool) (j : Fin L) : adTargetBit false z j = z j :=
  rfl

/-- `adTargetBit` when `branch = true`. -/
@[simp] theorem adTargetBit_true (z : Fin L → Bool) (j : Fin L) :
    adTargetBit true z j = !(z j) :=
  rfl

/-- Committed semi-static user set `S̃ = {slotIdx j (adTargetBit branch z j) | j ∈ [L]}`. -/
@[expose] def adTargSet (branch : Bool) (z : Fin L → Bool) : Finset (Fin (2 * L)) :=
  Finset.univ.image fun j ↦ slotIdx j (adTargetBit branch z j)

/-- Membership characterization for `adTargSet`. -/
theorem mem_adTargSet_iff (branch : Bool) (z : Fin L → Bool) {k : Fin (2 * L)} :
    k ∈ adTargSet branch z ↔ ∃ j : Fin L, slotIdx j (adTargetBit branch z j) = k := by
  simp [adTargSet]

/-- Slot membership characterization for `adTargSet`. -/
theorem slotIdx_mem_adTargSet_iff (branch : Bool) (z : Fin L → Bool) {i : Fin L} {b : Bool} :
    slotIdx i b ∈ adTargSet branch z ↔ adTargetBit branch z i = b := by
  rw [mem_adTargSet_iff]
  constructor
  · rintro ⟨j, h⟩; obtain ⟨rfl, hb⟩ := slotIdx_injective h; exact hb
  · rintro rfl; exact ⟨i, rfl⟩

/-- Target hybrid mode corresponding to `(branch, b)`:
- `(false, false) ↦ G₀'`, `(false, true) ↦ G₁'` (Lemma 5.2)
- `(true,  false) ↦ G₁'`, `(true,  true) ↦ G₂'` (Lemma 5.3). -/
@[expose] def adSimTargetMode (branch b : Bool) : ADGameMode :=
  match branch, b with
  | false, false => .g0
  | false, true => .g1
  | true, false => .g1
  | true, true => .g2

/-- `adSimTargetMode false false = .g0`. -/
@[simp] theorem adSimTargetMode_false_false : adSimTargetMode false false = .g0 := rfl

/-- `adSimTargetMode false true = .g1`. -/
@[simp] theorem adSimTargetMode_false_true : adSimTargetMode false true = .g1 := rfl

/-- `adSimTargetMode true false = .g1`. -/
@[simp] theorem adSimTargetMode_true_false : adSimTargetMode true false = .g1 := rfl

/-- `adSimTargetMode true true = .g2`. -/
@[simp] theorem adSimTargetMode_true_true : adSimTargetMode true true = .g2 := rfl

/-- Internal state of `adSSSimExp` during Phase 1 and Phase 2. -/
@[ext] structure ADSimState (L : ℕ) (USK_SS UPK_SS : Type) where
  /-- Generated user set `KQ`. -/
  kq : Finset (Fin L)
  /-- Corrupted user set `CQ`. -/
  cq : Finset (Fin L)
  /-- Decrypted user set `DQ`. -/
  dq : Finset (Fin L)
  /-- Complementary semi-static secret keys (`!(adTargetBit branch z i)`). -/
  extSks : Fin L → Option USK_SS
  /-- Assembled `DBE_AD` public keys. -/
  pks : Fin L → Option (ADUPK UPK_SS)
  /-- Lazily chosen secret bits `u_i` on `CQ ∪ DQ`. -/
  uBits : Fin L → Option Bool

/-- Initial empty simulator state. -/
@[expose, simps] def ADSimState.empty (L : ℕ) (USK_SS UPK_SS : Type) :
    ADSimState L USK_SS UPK_SS where
  kq := ∅
  cq := ∅
  dq := ∅
  extSks := fun _ ↦ none
  pks := fun _ ↦ none
  uBits := fun _ ↦ none

/-- Saved state between `adSSSimExp.init` and `adSSSimExp.phase1`. -/
structure ADSimInitState (L : ℕ) (VK SK_OTS : Type) where
  /-- Committed challenge bit vector `z*`. -/
  zStar : Fin L → Bool
  /-- Challenge OTS verification key `VK*`. -/
  vkStar : VK
  /-- Challenge OTS signing key `SK*`. -/
  skStar : SK_OTS

/-- Saved state between `adSSSimExp.phase1` and `adSSSimExp.phase2`. -/
structure ADSimChalState (L : ℕ) (PP USK_SS UPK_SS VK SK_OTS σ : Type) where
  /-- Committed challenge bit vector `z*`. -/
  zStar : Fin L → Bool
  /-- Challenge OTS verification key `VK*`. -/
  vkStar : VK
  /-- Challenge OTS signing key `SK*`. -/
  skStar : SK_OTS
  /-- Public parameters `PP`. -/
  pp : PP
  /-- Challenge recipient set `S*` submitted by `A`. -/
  sStar : Finset (Fin L)
  /-- Saved adversary state `stA`. -/
  stA : σ
  /-- Simulator state after Phase 1. -/
  simSt : ADSimState L USK_SS UPK_SS

/-- Phase-1 simulator handler for `adSSSimExp` (`B₁` in Lemmas 5.2 and 5.3). -/
@[expose] noncomputable def adSimPhase1Handler [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (branch : Bool) (zStar : Fin L → Bool) (vkStar : VK) (pp : PP)
    (chalPks : Fin (2 * L) → Option UPK_SS)
    (q : ADQuery1 L (ADCH L CH_SS CT_SKE Sig VK) AU) :
    StateT (ADSimState L USK_SS UPK_SS)
      (ProbOracleComp (SSDecSpec (2 * L) UPK_SS CH_SS K_SS VK))
      (ADQuery1Resp L (ADUSK USK_SS) (ADUPK UPK_SS) (ADCH L CH_SS CT_SKE Sig VK) CK AU q) :=
  fun st ↦
  match q with
  | .genKey i =>
    if i ∉ st.kq then
      let tb := adTargetBit branch zStar i
      match chalPks (slotIdx i tb) with
      | some pkTarg => do
        let (skExt, pkExt) ← ProbOracleComp.sample (dbeSS.genKey (slotIdx i (!tb)) pp)
        let adPk : ADUPK UPK_SS := if tb then ⟨pkExt, pkTarg⟩ else ⟨pkTarg, pkExt⟩
        let st' : ADSimState L USK_SS UPK_SS := {
          st with
          kq := insert i st.kq
          extSks := updateFin st.extSks i (some skExt)
          pks := updateFin st.pks i (some adPk)
        }
        return (some adPk, st')
      | none => return (none, st)
    else
      return (none, st)
  | .corrupt i =>
    if i ∈ st.kq ∧ i ∉ st.cq ∧ i ∉ st.dq then
      match st.extSks i with
      | some skExt =>
        let u := !(adTargetBit branch zStar i)
        let st' : ADSimState L USK_SS UPK_SS := {
          st with
          cq := insert i st.cq
          uBits := updateFin st.uBits i (some u)
        }
        return (some ⟨skExt, u⟩, st')
      | none => return (none, st)
    else
      return (none, st)
  | .decaps S ch i _au =>
    if S ⊆ st.kq \ st.cq ∧ i ∈ S then do
      let u ← match st.uBits i with
        | some u0 => pure u0
        | none => ProbOracleComp.sample ($ᵗ Bool)
      let st' : ADSimState L USK_SS UPK_SS := {
        st with
        dq := insert i st.dq
        uBits := updateFin st.uBits i (some u)
      }
      if ch.vk = vkStar ∨ !ots.verify ch.vk ch.cm ch.sig then
        return (none, st')
      else
        let use0 := decide (ch.cm.z i = u)
        let sSub := if use0 then adSubset0 S ch.cm.z else adSubset1 S ch.cm.z
        let chSub := if use0 then ch.cm.ch0 else ch.cm.ch1
        let ctSub := if use0 then ch.cm.ct0 else ch.cm.ct1
        let ssPks := expandADKeys (restrictKeys S st.pks)
        if u = adTargetBit branch zStar i then do
          let ckSSOpt ← ProbOracleComp.query
            (spec := SSDecSpec (2 * L) UPK_SS CH_SS K_SS VK)
            ⟨sSub, chSub, slotIdx i u, ssPks, ch.vk⟩
          return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub, st')
        else
          match st.extSks i with
          | some skExt => do
            let ckSSOpt ← ProbOracleComp.sample
              (dbeSS.decaps sSub chSub (slotIdx i u) skExt (restrictKeys sSub ssPks) pp ch.vk)
            return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub, st')
          | none => return (none, st')
    else
      return (none, st)

/-- `adSimPhase1Handler` behavior on key-generation queries. -/
theorem adSimPhase1Handler_genKey [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK) (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig) (branch : Bool) (zStar : Fin L → Bool)
    (vkStar : VK) (pp : PP) (chalPks : Fin (2 * L) → Option UPK_SS) (i : Fin L)
    (st : ADSimState L USK_SS UPK_SS) :
    (adSimPhase1Handler (AU := AU) dbeSS ske ots branch zStar vkStar pp chalPks (.genKey i)).run
        st =
      if i ∉ st.kq then
        let tb := adTargetBit branch zStar i
        match chalPks (slotIdx i tb) with
        | some pkTarg => do
          let (skExt, pkExt) ← ProbOracleComp.sample (dbeSS.genKey (slotIdx i (!tb)) pp)
          let adPk : ADUPK UPK_SS := if tb then ⟨pkExt, pkTarg⟩ else ⟨pkTarg, pkExt⟩
          let st' : ADSimState L USK_SS UPK_SS :=
            { st with
              kq := insert i st.kq, extSks := updateFin st.extSks i (some skExt),
              pks := updateFin st.pks i (some adPk) }
          return (some adPk, st')
        | none => return (none, st)
      else return (none, st) := rfl

/-- `adSimPhase1Handler` behavior on corruption queries. -/
theorem adSimPhase1Handler_corrupt [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK) (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig) (branch : Bool) (zStar : Fin L → Bool)
    (vkStar : VK) (pp : PP) (chalPks : Fin (2 * L) → Option UPK_SS) (i : Fin L)
    (st : ADSimState L USK_SS UPK_SS) :
    (adSimPhase1Handler (AU := AU) dbeSS ske ots branch zStar vkStar pp chalPks (.corrupt i)).run
        st =
      if i ∈ st.kq ∧ i ∉ st.cq ∧ i ∉ st.dq then
        match st.extSks i with
        | some skExt =>
          let u := !(adTargetBit branch zStar i)
          return (some ⟨skExt, u⟩,
            { st with cq := insert i st.cq, uBits := updateFin st.uBits i (some u) })
        | none => return (none, st)
      else return (none, st) := rfl

/-- `adSimPhase1Handler` behavior on decryption queries. -/
theorem adSimPhase1Handler_decaps [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK) (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig) (branch : Bool) (zStar : Fin L → Bool)
    (vkStar : VK) (pp : PP) (chalPks : Fin (2 * L) → Option UPK_SS) (S : Finset (Fin L))
    (ch : ADCH L CH_SS CT_SKE Sig VK) (i : Fin L) (au : AU) (st : ADSimState L USK_SS UPK_SS) :
    (adSimPhase1Handler (AU := AU) dbeSS ske ots branch zStar vkStar pp chalPks
      (.decaps S ch i au)).run st =
      if S ⊆ st.kq \ st.cq ∧ i ∈ S then do
        let u ← match st.uBits i with
          | some u0 => pure u0
          | none => ProbOracleComp.sample ($ᵗ Bool)
        let st' : ADSimState L USK_SS UPK_SS :=
          { st with dq := insert i st.dq, uBits := updateFin st.uBits i (some u) }
        if ch.vk = vkStar ∨ !ots.verify ch.vk ch.cm ch.sig then return (none, st')
        else
          let use0 := decide (ch.cm.z i = u)
          let sSub := if use0 then adSubset0 S ch.cm.z else adSubset1 S ch.cm.z
          let chSub := if use0 then ch.cm.ch0 else ch.cm.ch1
          let ctSub := if use0 then ch.cm.ct0 else ch.cm.ct1
          let ssPks := expandADKeys (restrictKeys S st.pks)
          if u = adTargetBit branch zStar i then do
            let ckSSOpt ← ProbOracleComp.query (spec := SSDecSpec (2 * L) UPK_SS CH_SS K_SS VK)
              ⟨sSub, chSub, slotIdx i u, ssPks, ch.vk⟩
            return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub, st')
          else match st.extSks i with
            | some skExt => do
              let ckSSOpt ← ProbOracleComp.sample
                (dbeSS.decaps sSub chSub (slotIdx i u) skExt (restrictKeys sSub ssPks) pp ch.vk)
              return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub, st')
            | none => return (none, st')
      else return (none, st) := rfl

/-- Phase-2 simulator handler for `adSSSimExp`. -/
@[expose] noncomputable def adSimPhase2Handler [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (branch : Bool) (zStar : Fin L → Bool) (vkStar : VK) (pp : PP)
    (chStar : ADCH L CH_SS CT_SKE Sig VK)
    (q : ADQuery2 L (ADCH L CH_SS CT_SKE Sig VK) AU) :
    StateT (ADSimState L USK_SS UPK_SS)
      (ProbOracleComp (SSDecSpec (2 * L) UPK_SS CH_SS K_SS VK)) (Option CK) := fun st ↦
  if q.users ⊆ st.kq \ st.cq ∧ q.idx ∈ q.users ∧ q.header ≠ chStar then do
    let u ← match st.uBits q.idx with
      | some u0 => pure u0
      | none => ProbOracleComp.sample ($ᵗ Bool)
    let st' : ADSimState L USK_SS UPK_SS := {
      st with
      dq := insert q.idx st.dq
      uBits := updateFin st.uBits q.idx (some u)
    }
    if q.header.vk = vkStar ∨ !ots.verify q.header.vk q.header.cm q.header.sig then
      return (none, st')
    else
      let use0 := decide (q.header.cm.z q.idx = u)
      let sSub := if use0 then adSubset0 q.users q.header.cm.z else adSubset1 q.users q.header.cm.z
      let chSub := if use0 then q.header.cm.ch0 else q.header.cm.ch1
      let ctSub := if use0 then q.header.cm.ct0 else q.header.cm.ct1
      let ssPks := expandADKeys (restrictKeys q.users st.pks)
      if u = adTargetBit branch zStar q.idx then do
        let ckSSOpt ← ProbOracleComp.query
          (spec := SSDecSpec (2 * L) UPK_SS CH_SS K_SS VK)
          ⟨sSub, chSub, slotIdx q.idx u, ssPks, q.header.vk⟩
        return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub, st')
      else
        match st.extSks q.idx with
        | some skExt => do
          let ckSSOpt ← ProbOracleComp.sample
            (dbeSS.decaps sSub chSub (slotIdx q.idx u) skExt (restrictKeys sSub ssPks) pp
              q.header.vk)
          return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub, st')
        | none => return (none, st')
  else
    return (none, st)

/-- State-transition law for `adSimPhase2Handler`. -/
theorem adSimPhase2Handler_run [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig]
    [DecidableEq VK] (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE) (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (branch : Bool) (zStar : Fin L → Bool) (vkStar : VK) (pp : PP)
    (chStar : ADCH L CH_SS CT_SKE Sig VK) (q : ADQuery2 L (ADCH L CH_SS CT_SKE Sig VK) AU)
    (st : ADSimState L USK_SS UPK_SS) :
    (adSimPhase2Handler dbeSS ske ots branch zStar vkStar pp chStar q).run st =
      if q.users ⊆ st.kq \ st.cq ∧ q.idx ∈ q.users ∧ q.header ≠ chStar then do
        let u ← match st.uBits q.idx with
          | some u0 => pure u0
          | none => ProbOracleComp.sample ($ᵗ Bool)
        let st' : ADSimState L USK_SS UPK_SS :=
          { st with dq := insert q.idx st.dq, uBits := updateFin st.uBits q.idx (some u) }
        if q.header.vk = vkStar ∨ !ots.verify q.header.vk q.header.cm q.header.sig then
          return (none, st')
        else
          let use0 := decide (q.header.cm.z q.idx = u)
          let sSub := if use0 then adSubset0 q.users q.header.cm.z
            else adSubset1 q.users q.header.cm.z
          let chSub := if use0 then q.header.cm.ch0 else q.header.cm.ch1
          let ctSub := if use0 then q.header.cm.ct0 else q.header.cm.ct1
          let ssPks := expandADKeys (restrictKeys q.users st.pks)
          if u = adTargetBit branch zStar q.idx then do
            let ckSSOpt ← ProbOracleComp.query (spec := SSDecSpec (2 * L) UPK_SS CH_SS K_SS VK)
              ⟨sSub, chSub, slotIdx q.idx u, ssPks, q.header.vk⟩
            return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub, st')
          else match st.extSks q.idx with
            | some skExt => do
              let ckSSOpt ← ProbOracleComp.sample
                (dbeSS.decaps sSub chSub (slotIdx q.idx u) skExt (restrictKeys sSub ssPks) pp
                  q.header.vk)
              return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub, st')
            | none => return (none, st')
      else return (none, st) := rfl

/-- Explicit SS-CCA adversary (`B₁` in Lemmas 5.2 and 5.3) reducing distinguishing `G₀'`/`G₁'`
(`branch = false`) or `G₁'`/`G₂'` (`branch = true`) to the SS-CCA security of `dbeSS`. -/
@[expose, simps] noncomputable def adSSSimExp [Fintype K_SS] [Nonempty K_SS] [Fintype CK]
    [Nonempty CK] [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (branch : Bool)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    SSCCAAdversary (2 * L) PP UPK_SS CH_SS K_SS VK
      (ADSimInitState L VK SK_OTS) (ADSimChalState L PP USK_SS UPK_SS VK SK_OTS σ) where
  init := do
    let zStar ← $ᵗ (Fin L → Bool)
    let (vkStar, skStar) ← ots.keyGen
    return (adTargSet branch zStar, vkStar, ⟨zStar, vkStar, skStar⟩)
  phase1 initSt pp chalPks := do
    let ((sStar, stA), simSt) ←
      (runADInSS (A.phase1 pp)
        (adSimPhase1Handler dbeSS ske ots branch initSt.zStar initSt.vkStar pp chalPks)).run
          (ADSimState.empty L USK_SS UPK_SS)
    let z := maskBits sStar initSt.zStar
    let sChal := if branch then adSubset1 sStar z else adSubset0 sStar z
    return (sChal, ⟨initSt.zStar, initSt.vkStar, initSt.skStar, pp, sStar, stA, simSt⟩)
  phase2 chalSt ssChal := do
    let (chSSChal, ckSSChal) := ssChal
    if chalSt.sStar ⊆ chalSt.simSt.kq \ chalSt.simSt.cq then
      let z := maskBits chalSt.sStar chalSt.zStar
      let s0 := adSubset0 chalSt.sStar z
      let s1 := adSubset1 chalSt.sStar z
      let ssPks := expandADKeys (restrictKeys chalSt.sStar chalSt.simSt.pks)
      let (ch0, k0, ch1, k1) ←
        if branch then do
          let (ch0, _) ← ProbOracleComp.sample
            (dbeSS.encaps s0 (restrictKeys s0 ssPks) chalSt.pp chalSt.vkStar)
          let rkSS0 ← ProbOracleComp.sample ($ᵗ K_SS)
          pure (ch0, rkSS0, chSSChal, ckSSChal)
        else do
          let (ch1, ckSS1) ← ProbOracleComp.sample
            (dbeSS.encaps s1 (restrictKeys s1 ssPks) chalSt.pp chalSt.vkStar)
          pure (chSSChal, ckSSChal, ch1, ckSS1)
      let ckReal ← ProbOracleComp.sample ($ᵗ CK)
      let ct0 ← ProbOracleComp.sample (ske.cipher.encrypt k0 ckReal)
      let ct1 ← ProbOracleComp.sample (ske.cipher.encrypt k1 ckReal)
      let cmStar : ADCM L CH_SS CT_SKE := ⟨ch0, ch1, ct0, ct1, z⟩
      let sigStar ← ProbOracleComp.sample (ots.sign chalSt.skStar cmStar)
      let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, chalSt.vkStar⟩
      let ckRand ← ProbOracleComp.sample ($ᵗ CK)
      let μ ← ProbOracleComp.sample ($ᵗ Bool)
      let ckChal := if μ then ckRand else ckReal
      let (guess, _) ←
        (runADInSS (A.phase2 chalSt.stA (chStar, ckChal))
          (adSimPhase2Handler dbeSS ske ots branch chalSt.zStar chalSt.vkStar chalSt.pp
            chStar)).run chalSt.simSt
      return guess == μ
    else
      let μ ← ProbOracleComp.sample ($ᵗ Bool)
      return false == μ

/-- Phase-1 query-count preservation: if `A.phase1 pp` makes at most `q₁` AD-CCA queries, then
`(adSSSimExp ... A).phase1` makes at most `q₁` SS-CCA decryption queries. -/
theorem adSSSimExp_phase1_isQueryBounded [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK]
    [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK) (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig) (branch : Bool)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ)
    {q₁ : ℕ} (hq₁ : ∀ pp, (A.phase1 pp).IsQueryBounded q₁)
    (st₀ : ADSimInitState L VK SK_OTS) (pp : PP) (chalPks : Fin (2 * L) → Option UPK_SS) :
    ((adSSSimExp dbeSS ske ots branch A).phase1 st₀ pp chalPks).IsQueryBounded q₁ := by
  have hstep : ∀ (q : ADQuery1 L (ADCH L CH_SS CT_SKE Sig VK) AU) st,
      ((adSimPhase1Handler dbeSS ske ots branch st₀.zStar st₀.vkStar pp chalPks q).run
        st).IsQueryBounded 1 := by
    intro q st
    cases q with
    | genKey i =>
      dsimp only [adSimPhase1Handler, StateT.run]
      by_cases hi : i ∉ st.kq
      · rw [ite_eq_left hi]
        cases chalPks (slotIdx i (adTargetBit branch st₀.zStar i)) with
        | none => exact OracleComp.IsCostBounded.pure _ 1
        | some pkTarg =>
          exact ((ProbOracleComp.isCostBounded_sample (fun _ ↦ 1) _).bind fun _ ↦
            OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      · rw [ite_eq_right hi]; exact OracleComp.IsCostBounded.pure _ 1
    | corrupt i =>
      dsimp only [adSimPhase1Handler, StateT.run]
      by_cases hc : i ∈ st.kq ∧ i ∉ st.cq ∧ i ∉ st.dq
      · rw [ite_eq_left hc]
        cases st.extSks i <;> exact OracleComp.IsCostBounded.pure _ 1
      · rw [ite_eq_right hc]; exact OracleComp.IsCostBounded.pure _ 1
    | decaps S ch i au =>
      dsimp only [adSimPhase1Handler, StateT.run]
      by_cases hd : S ⊆ st.kq \ st.cq ∧ i ∈ S
      · rw [ite_eq_left hd]
        have hbody (u : Bool) : (let st' : ADSimState L USK_SS UPK_SS :=
            { st with dq := insert i st.dq, uBits := updateFin st.uBits i (some u) }
          if ch.vk = st₀.vkStar ∨ !ots.verify ch.vk ch.cm ch.sig then return (none, st')
          else
            let use0 := decide (ch.cm.z i = u)
            let sSub := if use0 then adSubset0 S ch.cm.z else adSubset1 S ch.cm.z
            let chSub := if use0 then ch.cm.ch0 else ch.cm.ch1
            let ctSub := if use0 then ch.cm.ct0 else ch.cm.ct1
            let ssPks := expandADKeys (restrictKeys S st.pks)
            if u = adTargetBit branch st₀.zStar i then do
              let ckSSOpt ← ProbOracleComp.query (spec := SSDecSpec (2 * L) UPK_SS CH_SS K_SS VK)
                ⟨sSub, chSub, slotIdx i u, ssPks, ch.vk⟩
              return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub, st')
            else match st.extSks i with
              | some skExt => do
                let ckSSOpt ← ProbOracleComp.sample
                  (dbeSS.decaps sSub chSub (slotIdx i u) skExt (restrictKeys sSub ssPks) pp ch.vk)
                return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub, st')
              | none => return (none, st')).IsQueryBounded 1 := by
          dsimp only
          by_cases hbad : ch.vk = st₀.vkStar ∨ !ots.verify ch.vk ch.cm ch.sig
          · rw [ite_eq_left hbad]; exact OracleComp.IsCostBounded.pure _ 1
          · rw [ite_eq_right hbad]
            by_cases hut : u = adTargetBit branch st₀.zStar i
            · rw [ite_eq_left hut]
              have hq := ProbOracleComp.isCostBounded_query
                (spec := SSDecSpec (2 * L) UPK_SS CH_SS K_SS VK) (fun _ ↦ 1)
                ⟨if decide (ch.cm.z i = u) then adSubset0 S ch.cm.z else adSubset1 S ch.cm.z,
                 if decide (ch.cm.z i = u) then ch.cm.ch0 else ch.cm.ch1,
                 slotIdx i u, expandADKeys (restrictKeys S st.pks), ch.vk⟩
              exact (hq.bind fun _ ↦ OracleComp.IsCostBounded.pure _ 0).mono (by omega)
            · rw [ite_eq_right hut]
              cases st.extSks i with
              | none => exact OracleComp.IsCostBounded.pure _ 1
              | some skExt =>
                exact ((ProbOracleComp.isCostBounded_sample (fun _ ↦ 1) _).bind fun _ ↦
                  OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        cases st.uBits i with
        | some u0 =>
          exact OracleComp.IsCostBounded.bind (m := 1) (OracleComp.IsCostBounded.pure u0 0) hbody
        | none =>
          exact OracleComp.IsCostBounded.bind (m := 1)
            (ProbOracleComp.isCostBounded_sample (fun _ ↦ 1) _) hbody
      · rw [ite_eq_right hd]; exact OracleComp.IsCostBounded.pure _ 1
  have hrun := isQueryBounded_runADInSS (hq₁ pp)
    (adSimPhase1Handler dbeSS ske ots branch st₀.zStar st₀.vkStar pp chalPks) hstep
    (ADSimState.empty L USK_SS UPK_SS)
  exact (hrun.bind fun _ ↦ OracleComp.IsCostBounded.pure _ 0)

/-! ### Fixed-Key Eager Formulations (Lemmas A and B) -/

/-- Sample all `2 * L` underlying semi-static key pairs organized by user `i : Fin L`. -/
@[expose] def sampleAllADSlots (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (pp : PP) : ProbComp (Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) :=
  sampleFin L fun i ↦ do
    let kp0 ← dbeSS.genKey (slotIdx i false) pp
    let kp1 ← dbeSS.genKey (slotIdx i true) pp
    return (kp0, kp1)

/-- Characterization of `sampleAllADSlots` as a `sampleFin L` over user pairs. -/
theorem sampleAllADSlots_eq (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (pp : PP) :
    sampleAllADSlots dbeSS pp = sampleFin L fun i ↦ do
      let kp0 ← dbeSS.genKey (slotIdx i false) pp
      let kp1 ← dbeSS.genKey (slotIdx i true) pp
      return (kp0, kp1) := rfl

/-- Select slot `false` (`kp.1`) or slot `true` (`kp.2`) from a user's key-pair pair. -/
@[expose] def slotPair (kp : (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (b : Bool) :
    USK_SS × UPK_SS :=
  if b then kp.2 else kp.1

/-- `slotPair kp false = kp.1`. -/
@[simp] theorem slotPair_false (kp : (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) :
    slotPair kp false = kp.1 := rfl

/-- `slotPair kp true = kp.2`. -/
@[simp] theorem slotPair_true (kp : (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) :
    slotPair kp true = kp.2 := rfl

/-- Extract `ADUPK` from a user's pair of semi-static key pairs. -/
@[expose, simps] def adPkOf (kp : (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) : ADUPK UPK_SS :=
  ⟨kp.1.2, kp.2.2⟩

/-- Minimal tracking state `(KQ, CQ, DQ, uVis)` for the fixed-key eager games. -/
@[ext] structure ADKeySets (L : ℕ) where
  /-- Generated user set `KQ`. -/
  kq : Finset (Fin L)
  /-- Corrupted user set `CQ`. -/
  cq : Finset (Fin L)
  /-- Decrypted user set `DQ`. -/
  dq : Finset (Fin L)
  /-- Revealed bits `u_i` on `CQ ∪ DQ`. -/
  uVis : Fin L → Option Bool

/-- Initial empty tracking state. -/
@[expose, simps] def ADKeySets.empty (L : ℕ) : ADKeySets L where
  kq := ∅
  cq := ∅
  dq := ∅
  uVis := fun _ ↦ none

/-- Reconstruct public key table `Fin L → Option (ADUPK UPK_SS)` on `kq` from `allKps`. -/
@[expose] def pksOfAll (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS))
    (kq : Finset (Fin L)) : Fin L → Option (ADUPK UPK_SS) :=
  fun j ↦ if j ∈ kq then some (adPkOf (allKps j)) else none

/-- Evaluating `pksOfAll` at `j ∈ kq`. -/
@[simp] theorem pksOfAll_of_mem (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS))
    {kq : Finset (Fin L)} {j : Fin L} (hj : j ∈ kq) :
    pksOfAll allKps kq j = some (adPkOf (allKps j)) := by
  simp [pksOfAll, hj]

/-- Evaluating `pksOfAll` outside `kq`. -/
@[simp] theorem pksOfAll_of_not_mem (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS))
    {kq : Finset (Fin L)} {j : Fin L} (hj : j ∉ kq) :
    pksOfAll allKps kq j = none := by
  simp [pksOfAll, hj]

/-- Pointwise evaluation of `pksOfAll`. -/
theorem pksOfAll_apply (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS))
    (kq : Finset (Fin L)) (j : Fin L) :
    pksOfAll allKps kq j = if j ∈ kq then some (adPkOf (allKps j)) else none := rfl

/-- Reconstruct `ADState` from `allKps`, `u`, and `(kq, cq, dq)`. -/
@[expose, simps -fullyApplied] def mkRealADState
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS))
    (u : Fin L → Bool) (ks : ADKeySets L) : ADState L (ADUSK USK_SS) (ADUPK UPK_SS) where
  kq := ks.kq
  cq := ks.cq
  dq := ks.dq
  sks := fun j ↦ if j ∈ ks.kq then some ⟨(slotPair (allKps j) (u j)).1, u j⟩ else none
  pks := pksOfAll allKps ks.kq

/-- Reconstruct `ADSimState` from `allKps`, `branch`, `z`, and `ks`. -/
@[expose, simps -fullyApplied] def mkSimADState
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS))
    (branch : Bool) (z : Fin L → Bool) (ks : ADKeySets L) : ADSimState L USK_SS UPK_SS where
  kq := ks.kq
  cq := ks.cq
  dq := ks.dq
  extSks := fun j ↦
    if j ∈ ks.kq then some (slotPair (allKps j) (!(adTargetBit branch z j))).1 else none
  pks := pksOfAll allKps ks.kq
  uBits := ks.uVis

/-- Embed the target-slot key pairs from `allKps` into a `Fin (2 * L)` table matching `adTargSet`.
-/
@[expose] def embedTargKeys (branch : Bool) (z : Fin L → Bool)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) :
    Fin (2 * L) → Option (USK_SS × UPK_SS) :=
  fun k ↦
    let j : Fin L := ⟨k.val / 2, by omega⟩
    let isOddSlot : Bool := decide (k.val % 2 = 0)
    if isOddSlot = adTargetBit branch z j then some (slotPair (allKps j) isOddSlot) else none

/-- Pointwise evaluation of `embedTargKeys`. -/
theorem embedTargKeys_apply (branch : Bool) (z : Fin L → Bool)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (k : Fin (2 * L)) :
    embedTargKeys branch z allKps k =
      let j : Fin L := ⟨k.val / 2, by omega⟩
      let isOddSlot : Bool := decide (k.val % 2 = 0)
      if isOddSlot = adTargetBit branch z j then some (slotPair (allKps j) isOddSlot) else none :=
  rfl

/-- Core challenge-message generator with an explicit challenge bit vector `zRaw`. -/
@[expose] noncomputable def adGameChallengeBodyWithZ [Fintype K_SS] [Nonempty K_SS] [Fintype CK]
    [Nonempty CK] (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE) (mode : ADGameMode) (sStar : Finset (Fin L))
    (pks : Fin L → Option (ADUPK UPK_SS)) (pp : PP) (vkStar : VK) (zRaw : Fin L → Bool) :
    ProbComp (ADCM L CH_SS CT_SKE × CK) := do
  let z := maskBits sStar zRaw
  let s0 := adSubset0 sStar z; let s1 := adSubset1 sStar z; let ssPks := expandADKeys pks
  let (ch0, ckSS0) ← dbeSS.encaps s0 (restrictKeys s0 ssPks) pp vkStar
  let (ch1, ckSS1) ← dbeSS.encaps s1 (restrictKeys s1 ssPks) pp vkStar
  let rkSS0 ← $ᵗ K_SS; let rkSS1 ← $ᵗ K_SS; let ck ← $ᵗ CK; let rk0 ← $ᵗ CK; let rk1 ← $ᵗ CK
  let k0 := match mode with | .g0 => ckSS0 | _ => rkSS0
  let k1 := match mode with | .g0 | .g1 => ckSS1 | _ => rkSS1
  let m0 := match mode with | .g0 | .g1 | .g2 => ck | .g3 | .g4 => rk0
  let m1 := match mode with | .g4 => rk1 | _ => ck
  let ct0 ← ske.cipher.encrypt k0 m0; let ct1 ← ske.cipher.encrypt k1 m1
  return (⟨ch0, ch1, ct0, ct1, z⟩, ck)

/-- Evaluation law for `adGameChallengeBodyWithZ`. -/
theorem eval_adGameChallengeBodyWithZ [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK) (ske : SKEScheme K_SS CK CT_SKE)
    (mode : ADGameMode) (sStar : Finset (Fin L)) (pks : Fin L → Option (ADUPK UPK_SS)) (pp : PP)
    (vkStar : VK) (zRaw : Fin L → Bool) :
    ProbComp.eval (adGameChallengeBodyWithZ dbeSS ske mode sStar pks pp vkStar zRaw) =
      let z := maskBits sStar zRaw; let s0 := adSubset0 sStar z; let s1 := adSubset1 sStar z
      let ssPks := expandADKeys pks
      (ProbComp.eval (dbeSS.encaps s0 (restrictKeys s0 ssPks) pp vkStar)).bind fun ⟨ch0, c0⟩ ↦
        (ProbComp.eval (dbeSS.encaps s1 (restrictKeys s1 ssPks) pp vkStar)).bind fun ⟨ch1, c1⟩ ↦
          (PMF.uniformOfFintype K_SS).bind fun rk0 ↦ (PMF.uniformOfFintype K_SS).bind fun rk1 ↦
            (PMF.uniformOfFintype CK).bind fun ck ↦
              (PMF.uniformOfFintype CK).bind fun r0 ↦ (PMF.uniformOfFintype CK).bind fun r1 ↦
                let k0 := match mode with | .g0 => c0 | _ => rk0
                let k1 := match mode with | .g0 | .g1 => c1 | _ => rk1
                let m0 := match mode with | .g0 | .g1 | .g2 => ck | .g3 | .g4 => r0
                let m1 := match mode with | .g4 => r1 | _ => ck
                (ProbComp.eval (ske.cipher.encrypt k0 m0)).bind fun ct0 ↦
                  (ProbComp.eval (ske.cipher.encrypt k1 m1)).bind fun ct1 ↦
                    PMF.pure (⟨ch0, ch1, ct0, ct1, z⟩, ck) := by
  simp only [adGameChallengeBodyWithZ, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]

/-- `adGameChallengeBody` samples uniform `z` and runs `adGameChallengeBodyWithZ`. -/
theorem eval_adGameChallengeBody_eq_bind_withZ [Fintype K_SS] [Nonempty K_SS] [Fintype CK]
    [Nonempty CK] (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE) (mode : ADGameMode) (sStar : Finset (Fin L))
    (pks : Fin L → Option (ADUPK UPK_SS)) (pp : PP) (vkStar : VK) :
    ProbComp.eval (adGameChallengeBody dbeSS ske mode sStar pks pp vkStar) =
      (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
        ProbComp.eval (adGameChallengeBodyWithZ dbeSS ske mode sStar pks pp vkStar z) := by
  cases mode <;> simp [eval_adGameChallengeBody, eval_adGameChallengeBodyWithZ]

/-- Fixed-key Phase-1 oracle for `G_j'` using pre-sampled `(allKps, u)`. -/
@[expose] def adRealPhase1Eager [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK) (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig) (vkStar : VK) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (u : Fin L → Bool)
    (q : ADQuery1 L (ADCH L CH_SS CT_SKE Sig VK) AU) :
    StateT (ADKeySets L) ProbComp
      (ADQuery1Resp L (ADUSK USK_SS) (ADUPK UPK_SS) (ADCH L CH_SS CT_SKE Sig VK) CK AU q) :=
  fun ks ↦ match q with
  | .genKey i =>
    if i ∉ ks.kq then return (some (adPkOf (allKps i)), { ks with kq := insert i ks.kq })
    else return (none, ks)
  | .corrupt i =>
    if i ∈ ks.kq ∧ i ∉ ks.cq ∧ i ∉ ks.dq then
      return (some ⟨(slotPair (allKps i) (u i)).1, u i⟩,
        { ks with cq := insert i ks.cq, uVis := updateFin ks.uVis i (some (u i)) })
    else return (none, ks)
  | .decaps S ch i au =>
    if S ⊆ ks.kq \ ks.cq ∧ i ∈ S then
      let ks' : ADKeySets L :=
        { ks with dq := insert i ks.dq, uVis := updateFin ks.uVis i (some (u i)) }
      if ch.vk = vkStar then return (none, ks')
      else do
        let res ← dbeADDecaps dbeSS ske ots S ch i ⟨(slotPair (allKps i) (u i)).1, u i⟩
          (restrictKeys S (pksOfAll allKps ks.kq)) pp au
        return (res, ks')
    else return (none, ks)

/-- `adRealPhase1Eager` behavior on key-generation queries. -/
theorem adRealPhase1Eager_genKey [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK) (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig) (vkStar : VK) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (u : Fin L → Bool) (i : Fin L)
    (ks : ADKeySets L) :
    (adRealPhase1Eager (AU := AU) dbeSS ske ots vkStar pp allKps u (.genKey i)).run ks =
      if i ∉ ks.kq then return (some (adPkOf (allKps i)), { ks with kq := insert i ks.kq })
      else return (none, ks) := rfl

/-- `adRealPhase1Eager` behavior on corruption queries. -/
theorem adRealPhase1Eager_corrupt [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK) (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig) (vkStar : VK) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (u : Fin L → Bool) (i : Fin L)
    (ks : ADKeySets L) :
    (adRealPhase1Eager (AU := AU) dbeSS ske ots vkStar pp allKps u (.corrupt i)).run ks =
      if i ∈ ks.kq ∧ i ∉ ks.cq ∧ i ∉ ks.dq then
        return (some ⟨(slotPair (allKps i) (u i)).1, u i⟩,
          { ks with cq := insert i ks.cq, uVis := updateFin ks.uVis i (some (u i)) })
      else return (none, ks) := rfl

/-- `adRealPhase1Eager` behavior on decryption queries. -/
theorem adRealPhase1Eager_decaps [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK) (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig) (vkStar : VK) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (u : Fin L → Bool)
    (S : Finset (Fin L)) (ch : ADCH L CH_SS CT_SKE Sig VK) (i : Fin L) (au : AU)
    (ks : ADKeySets L) :
    (adRealPhase1Eager (AU := AU) dbeSS ske ots vkStar pp allKps u (.decaps S ch i au)).run ks =
      if S ⊆ ks.kq \ ks.cq ∧ i ∈ S then
        let ks' : ADKeySets L :=
          { ks with dq := insert i ks.dq, uVis := updateFin ks.uVis i (some (u i)) }
        if ch.vk = vkStar then return (none, ks')
        else do
          let res ← dbeADDecaps dbeSS ske ots S ch i ⟨(slotPair (allKps i) (u i)).1, u i⟩
            (restrictKeys S (pksOfAll allKps ks.kq)) pp au
          return (res, ks')
      else return (none, ks) := rfl

/-- Fixed-key Phase-2 oracle for `G_j'` using pre-sampled `(allKps, u)`. -/
@[expose] def adRealPhase2Eager [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig]
    [DecidableEq VK] (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE) (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (vkStar : VK) (pp : PP) (chStar : ADCH L CH_SS CT_SKE Sig VK)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (u : Fin L → Bool)
    (q : ADQuery2 L (ADCH L CH_SS CT_SKE Sig VK) AU) :
    StateT (ADKeySets L) ProbComp (Option CK) := fun ks ↦
  if q.users ⊆ ks.kq \ ks.cq ∧ q.idx ∈ q.users ∧ q.header ≠ chStar then
    let ks' : ADKeySets L :=
      { ks with dq := insert q.idx ks.dq, uVis := updateFin ks.uVis q.idx (some (u q.idx)) }
    if q.header.vk = vkStar then return (none, ks')
    else do
      let res ← dbeADDecaps dbeSS ske ots q.users q.header q.idx
        ⟨(slotPair (allKps q.idx) (u q.idx)).1, u q.idx⟩
        (restrictKeys q.users (pksOfAll allKps ks.kq)) pp q.aux
      return (res, ks')
  else return (none, ks)

/-- State-transition law for `adRealPhase2Eager`. -/
theorem adRealPhase2Eager_run [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig]
    [DecidableEq VK] (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE) (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (vkStar : VK) (pp : PP) (chStar : ADCH L CH_SS CT_SKE Sig VK)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (u : Fin L → Bool)
    (q : ADQuery2 L (ADCH L CH_SS CT_SKE Sig VK) AU) (ks : ADKeySets L) :
    (adRealPhase2Eager dbeSS ske ots vkStar pp chStar allKps u q).run ks =
      if q.users ⊆ ks.kq \ ks.cq ∧ q.idx ∈ q.users ∧ q.header ≠ chStar then
        let ks' : ADKeySets L :=
          { ks with dq := insert q.idx ks.dq, uVis := updateFin ks.uVis q.idx (some (u q.idx)) }
        if q.header.vk = vkStar then return (none, ks')
        else do
          let res ← dbeADDecaps dbeSS ske ots q.users q.header q.idx
            ⟨(slotPair (allKps q.idx) (u q.idx)).1, u q.idx⟩
            (restrictKeys q.users (pksOfAll allKps ks.kq)) pp q.aux
          return (res, ks')
      else return (none, ks) := rfl

/-- Fixed-key Phase-1 oracle for the simulator using pre-sampled `allKps`, `z`, and lazy `uVis`. -/
@[expose] noncomputable def adSimPhase1Eager [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK) (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig) (branch : Bool) (vkStar : VK) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (z : Fin L → Bool)
    (q : ADQuery1 L (ADCH L CH_SS CT_SKE Sig VK) AU) :
    StateT (ADKeySets L) ProbComp
      (ADQuery1Resp L (ADUSK USK_SS) (ADUPK UPK_SS) (ADCH L CH_SS CT_SKE Sig VK) CK AU q) :=
  fun ks ↦ match q with
  | .genKey i =>
    if i ∉ ks.kq then return (some (adPkOf (allKps i)), { ks with kq := insert i ks.kq })
    else return (none, ks)
  | .corrupt i =>
    if i ∈ ks.kq ∧ i ∉ ks.cq ∧ i ∉ ks.dq then
      let ui := !(adTargetBit branch z i)
      return (some ⟨(slotPair (allKps i) ui).1, ui⟩,
        { ks with cq := insert i ks.cq, uVis := updateFin ks.uVis i (some ui) })
    else return (none, ks)
  | .decaps S ch i au =>
    if S ⊆ ks.kq \ ks.cq ∧ i ∈ S then do
      let ui ← match ks.uVis i with | some u0 => pure u0 | none => $ᵗ Bool
      let ks' : ADKeySets L :=
        { ks with dq := insert i ks.dq, uVis := updateFin ks.uVis i (some ui) }
      if ch.vk = vkStar then return (none, ks')
      else do
        let res ← dbeADDecaps dbeSS ske ots S ch i ⟨(slotPair (allKps i) ui).1, ui⟩
          (restrictKeys S (pksOfAll allKps ks.kq)) pp au
        return (res, ks')
    else return (none, ks)

/-- `adSimPhase1Eager` behavior on key-generation queries. -/
theorem adSimPhase1Eager_genKey [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK) (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig) (branch : Bool) (vkStar : VK) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (z : Fin L → Bool) (i : Fin L)
    (ks : ADKeySets L) :
    (adSimPhase1Eager (AU := AU) dbeSS ske ots branch vkStar pp allKps z (.genKey i)).run ks =
      if i ∉ ks.kq then return (some (adPkOf (allKps i)), { ks with kq := insert i ks.kq })
      else return (none, ks) := rfl

/-- `adSimPhase1Eager` behavior on corruption queries. -/
theorem adSimPhase1Eager_corrupt [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK) (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig) (branch : Bool) (vkStar : VK) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (z : Fin L → Bool) (i : Fin L)
    (ks : ADKeySets L) :
    (adSimPhase1Eager (AU := AU) dbeSS ske ots branch vkStar pp allKps z (.corrupt i)).run ks =
      if i ∈ ks.kq ∧ i ∉ ks.cq ∧ i ∉ ks.dq then
        let ui := !(adTargetBit branch z i)
        return (some ⟨(slotPair (allKps i) ui).1, ui⟩,
          { ks with cq := insert i ks.cq, uVis := updateFin ks.uVis i (some ui) })
      else return (none, ks) := rfl

/-- `adSimPhase1Eager` behavior on decryption queries. -/
theorem adSimPhase1Eager_decaps [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK) (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig) (branch : Bool) (vkStar : VK) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (z : Fin L → Bool)
    (S : Finset (Fin L)) (ch : ADCH L CH_SS CT_SKE Sig VK) (i : Fin L) (au : AU)
    (ks : ADKeySets L) :
    (adSimPhase1Eager (AU := AU) dbeSS ske ots branch vkStar pp allKps z
      (.decaps S ch i au)).run ks =
      if S ⊆ ks.kq \ ks.cq ∧ i ∈ S then do
        let ui ← match ks.uVis i with | some u0 => pure u0 | none => $ᵗ Bool
        let ks' : ADKeySets L :=
          { ks with dq := insert i ks.dq, uVis := updateFin ks.uVis i (some ui) }
        if ch.vk = vkStar then return (none, ks')
        else do
          let res ← dbeADDecaps dbeSS ske ots S ch i ⟨(slotPair (allKps i) ui).1, ui⟩
            (restrictKeys S (pksOfAll allKps ks.kq)) pp au
          return (res, ks')
      else return (none, ks) := rfl

/-- Fixed-key Phase-2 oracle for the simulator using pre-sampled `allKps` and lazy `uVis`. -/
@[expose] noncomputable def adSimPhase2Eager [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (vkStar : VK) (pp : PP) (chStar : ADCH L CH_SS CT_SKE Sig VK)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS))
    (q : ADQuery2 L (ADCH L CH_SS CT_SKE Sig VK) AU) :
    StateT (ADKeySets L) ProbComp (Option CK) := fun ks ↦
  if q.users ⊆ ks.kq \ ks.cq ∧ q.idx ∈ q.users ∧ q.header ≠ chStar then do
    let ui ← match ks.uVis q.idx with
      | some u0 => pure u0
      | none => $ᵗ Bool
    let ks' : ADKeySets L :=
      { ks with dq := insert q.idx ks.dq, uVis := updateFin ks.uVis q.idx (some ui) }
    if q.header.vk = vkStar then
      return (none, ks')
    else do
      let res ← dbeADDecaps dbeSS ske ots q.users q.header q.idx
        ⟨(slotPair (allKps q.idx) ui).1, ui⟩
        (restrictKeys q.users (pksOfAll allKps ks.kq)) pp q.aux
      return (res, ks')
  else
    return (none, ks)

/-- State-transition law for `adSimPhase2Eager`. -/
theorem adSimPhase2Eager_run [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig]
    [DecidableEq VK] (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE) (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (vkStar : VK) (pp : PP) (chStar : ADCH L CH_SS CT_SKE Sig VK)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS))
    (q : ADQuery2 L (ADCH L CH_SS CT_SKE Sig VK) AU) (ks : ADKeySets L) :
    (adSimPhase2Eager dbeSS ske ots vkStar pp chStar allKps q).run ks =
      if q.users ⊆ ks.kq \ ks.cq ∧ q.idx ∈ q.users ∧ q.header ≠ chStar then do
        let ui ← match ks.uVis q.idx with | some u0 => pure u0 | none => $ᵗ Bool
        let ks' : ADKeySets L :=
          { ks with dq := insert q.idx ks.dq, uVis := updateFin ks.uVis q.idx (some ui) }
        if q.header.vk = vkStar then return (none, ks')
        else do
          let res ← dbeADDecaps dbeSS ske ots q.users q.header q.idx
            ⟨(slotPair (allKps q.idx) ui).1, ui⟩
            (restrictKeys q.users (pksOfAll allKps ks.kq)) pp q.aux
          return (res, ks')
      else return (none, ks) := rfl

section EagerExperiments

variable [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK]

/-- Fixed-key Challenge + Phase-2 continuation for `G_j'` (`useLazyU = false`) or the simulator
(`useLazyU = true`). -/
@[expose] noncomputable def adEagerChalPhase2 [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK] (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE) (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (mode : ADGameMode) (vkStar : VK) (skStar : SK_OTS) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (u z : Fin L → Bool)
    (useLazyU : Bool) (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) (p : (Finset (Fin L) × σ) × ADKeySets L) :
    Experiment := do
  let ((sStar, stA), ks) := p
  if sStar ⊆ ks.kq \ ks.cq then
    let (cmStar, ckReal) ← adGameChallengeBodyWithZ dbeSS ske mode sStar
      (restrictKeys sStar (pksOfAll allKps ks.kq)) pp vkStar z
    let sigStar ← ots.sign skStar cmStar
    let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
    let ckRand ← $ᵗ CK; let μ ← $ᵗ Bool; let ckChal := if μ then ckRand else ckReal
    let (guess, _) ← if useLazyU then
        ((A.phase2 stA (chStar, ckChal)).runState
          (adSimPhase2Eager dbeSS ske ots vkStar pp chStar allKps)).run ks
      else ((A.phase2 stA (chStar, ckChal)).runState
          (adRealPhase2Eager dbeSS ske ots vkStar pp chStar allKps u)).run ks
    return guess == μ
  else let μ ← $ᵗ Bool; return false == μ

/-- Evaluation law for `adEagerChalPhase2`. -/
theorem eval_adEagerChalPhase2 [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig]
    [DecidableEq VK] (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE) (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (mode : ADGameMode) (vkStar : VK) (skStar : SK_OTS) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (u z : Fin L → Bool)
    (useLazyU : Bool) (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) (sStar : Finset (Fin L)) (stA : σ)
    (ks : ADKeySets L) :
    ProbComp.eval (adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp allKps u z useLazyU A
      ((sStar, stA), ks)) =
      if sStar ⊆ ks.kq \ ks.cq then
        (ProbComp.eval (adGameChallengeBodyWithZ dbeSS ske mode sStar
          (restrictKeys sStar (pksOfAll allKps ks.kq)) pp vkStar z)).bind fun ⟨cmStar, ckReal⟩ ↦
          (ProbComp.eval (ots.sign skStar cmStar)).bind fun sigStar ↦
            let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
            (PMF.uniformOfFintype CK).bind fun ckRand ↦ (PMF.uniformOfFintype Bool).bind fun μ ↦
              let ckChal := if μ then ckRand else ckReal
              (ProbComp.eval (if useLazyU then
                  ((A.phase2 stA (chStar, ckChal)).runState
                    (adSimPhase2Eager dbeSS ske ots vkStar pp chStar allKps)).run ks
                else ((A.phase2 stA (chStar, ckChal)).runState
                    (adRealPhase2Eager dbeSS ske ots vkStar pp chStar allKps u)).run ks)).bind
                fun x ↦ PMF.pure (x.1 == μ)
      else (PMF.uniformOfFintype Bool).bind fun μ ↦ PMF.pure (false == μ) := by
  by_cases hs : sStar ⊆ ks.kq \ ks.cq <;> cases useLazyU <;>
    simp only [adEagerChalPhase2, hs, ↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]

/-- Fixed-key `G_j'` experiment for fixed `(vkStar, skStar, pp, allKps, u, z)`. -/
@[expose] noncomputable def adRealEagerExp [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK] (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE) (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (mode : ADGameMode) (vkStar : VK) (skStar : SK_OTS) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (u z : Fin L → Bool)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) : Experiment := do
  let out ← ((A.phase1 pp).runState
    (adRealPhase1Eager dbeSS ske ots vkStar pp allKps u)).run (ADKeySets.empty L)
  adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp allKps u z false A out

/-- Evaluation law for `adRealEagerExp`. -/
theorem eval_adRealEagerExp [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig]
    [DecidableEq VK] (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE) (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (mode : ADGameMode) (vkStar : VK) (skStar : SK_OTS) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (u z : Fin L → Bool)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    ProbComp.eval (adRealEagerExp dbeSS ske ots mode vkStar skStar pp allKps u z A) =
      (ProbComp.eval (((A.phase1 pp).runState
        (adRealPhase1Eager dbeSS ske ots vkStar pp allKps u)).run (ADKeySets.empty L))).bind
          fun out ↦ ProbComp.eval
            (adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp allKps u z false A out) := by
  simp only [adRealEagerExp, ProbComp.eval_bind]

/-- Fixed-key simulator experiment for fixed `(vkStar, skStar, pp, allKps, z)`. -/
@[expose] noncomputable def adSimEagerExp [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK] (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE) (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (branch : Bool) (mode : ADGameMode) (vkStar : VK) (skStar : SK_OTS) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (z : Fin L → Bool)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) : Experiment := do
  let out ← ((A.phase1 pp).runState
    (adSimPhase1Eager dbeSS ske ots branch vkStar pp allKps z)).run (ADKeySets.empty L)
  adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp allKps (fun _ ↦ false) z true A out

/-- Evaluation law for `adSimEagerExp`. -/
theorem eval_adSimEagerExp [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig]
    [DecidableEq VK] (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE) (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (branch : Bool) (mode : ADGameMode) (vkStar : VK) (skStar : SK_OTS) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (z : Fin L → Bool)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    ProbComp.eval (adSimEagerExp dbeSS ske ots branch mode vkStar skStar pp allKps z A) =
      (ProbComp.eval (((A.phase1 pp).runState
        (adSimPhase1Eager dbeSS ske ots branch vkStar pp allKps z)).run (ADKeySets.empty L))).bind
          fun out ↦ ProbComp.eval (adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp allKps
            (fun _ ↦ false) z true A out) := by
  simp only [adSimEagerExp, ProbComp.eval_bind]

end EagerExperiments

theorem runState_step_inl' {Q σs α : Type} {spec : OracleSpec Q}
    (O : (q : Q) → StateT σs ProbComp (spec q)) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp spec α) (s : σs) :
    (ProbOracleComp.runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) O).run s =
      ProbComp.unifFin n >>= fun x ↦ (ProbOracleComp.runState (cont x) O).run s := by
  rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runState_bind]
  have hq : ProbOracleComp.runState (OracleComp.query (Sum.inl n) : ProbOracleComp spec _) O =
      StateT.lift (ProbComp.unifFin n) := by
    rw [ProbOracleComp.runState, OracleComp.interpret_query]
  rw [hq]; simp [StateT.run_bind]

theorem runState_step_inr' {Q σs α : Type} {spec : OracleSpec Q}
    (O : (q : Q) → StateT σs ProbComp (spec q)) (q : Q)
    (cont : spec q → ProbOracleComp spec α) (s : σs) :
    (ProbOracleComp.runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont) O).run s =
      (O q).run s >>= fun p ↦ (ProbOracleComp.runState (cont p.1) O).run p.2 := by
  rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runState_bind]
  have hq : ProbOracleComp.runState (OracleComp.query (Sum.inr q) : ProbOracleComp spec _) O =
      O q := by
    rw [ProbOracleComp.runState, OracleComp.interpret_query]
  rw [hq, StateT.run_bind]


end ADSimulator

end Papers.arxiv_2506_10338
