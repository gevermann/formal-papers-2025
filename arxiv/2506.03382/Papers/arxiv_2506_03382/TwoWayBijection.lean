module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Palazzo, Luca Roversi, "Towards a
   Characterization of Two-way Bijections in a Reversible Computational Model",
   arXiv:2506.03382, https://arxiv.org/abs/2506.03382. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03382.Completeness
public import Papers.arxiv_2506_03382.Soundness

/-!
# Section 5: `ForNo` Characterizes Two-Way Bijections (Theorem 4)

This module formalizes Section 5 (`two-ways-bijection.tex` and `forno-two-way-schema-prova.tex`) of
Matteo Palazzo and Luca Roversi (`arXiv:2506.03382`) under standard Lean axioms:

1. **Equivalence of `ForNo` computability and `FPTIME`** (`forNoComputable_iff_inFPTIME`), combining
   Corollary 1 (`corollary_1_fptime_completeness`) and Theorem 3 (`theorem_3_forno_fptime_sound`).
2. **`COPY`, Bennett's trick `B[T]`, and the zero-garbage composition `R_f = B[T_f] ; -B[T_{f⁻¹}]`**
   (`copyWordTerm`, `bennettTerm`, `zeroGarbageBijectionTerm`, `eval_bennettTerm`).
3. **Theorem 4** (`theorem_4_forno_characterizes_two_way_bijection`): a bijection
   $f : \Sigma^* \to \Sigma^*$ is a two-way bijection if and only if `ForNo` computes $f$ with
   zero-garbage.
4. **Intended-domain joint non-vacuity witness** (`bitReverseNot`, `bitReverseNotTerm`,
   `bitReverseNot_twoWayBijection_and_forNoZeroGarbage`): an explicit non-trivial involution on
   `List Bool` computed with zero-garbage by a concrete `ForNo` program.

## Main definitions

- `Papers.arxiv_2506_03382.copyWordTerm`, `bennettTerm`, `zeroGarbageBijectionTerm`: the Section 5
  reversible `COPY(x; y)` macro, Bennett's trick $B[T]$, and $R_f = B[T_f] ; -B[T_{f^{-1}}]$.
- `Papers.arxiv_2506_03382.bitReverseNot`, `bitReverseNotTerm`: non-degenerate bit-flipping word
  reversal on `List Bool` and its concrete zero-garbage `ForNo` implementation.

## Main results

- `Papers.arxiv_2506_03382.forNoComputable_iff_inFPTIME`: `ForNoComputable f ↔ InFPTIME f`.
- `Papers.arxiv_2506_03382.forno_zero_garbage_imp_two_way_bijection`: the *"If"* direction of
  Theorem 4 (`two-ways-bijection.tex:19-26`).
- `Papers.arxiv_2506_03382.two_way_bijection_imp_forno_zero_garbage`: the *"Only if"* direction of
  Theorem 4 (`two-ways-bijection.tex:28-43`, `Fig. 3`).
- `Papers.arxiv_2506_03382.theorem_4_forno_characterizes_two_way_bijection`: Theorem 4
  (`theorem:forno_characterize_two-way`, `two-ways-bijection.tex:14-16`).
- `Papers.arxiv_2506_03382.bitReverseNot_twoWayBijection_and_forNoZeroGarbage`: joint non-vacuity
  witness on `List Bool`.
-/

public section

open Function PaperLib.Computability

namespace Papers.arxiv_2506_03382

/-! ## 1. Equivalence of `ForNo` Computability and `FPTIME` -/

/-- Combining Corollary 1 (`corollary_1_fptime_completeness`) and Theorem 3
(`forNoComputable_imp_inFPTIME`): a total word function $f : \mathrm{Sym}^* \to \mathrm{Sym}^*$ is
computable in `ForNo` (allowing garbage) if and only if $f \in \mathsf{FPTIME}$. -/
theorem forNoComputable_iff_inFPTIME {Sym : Type*} [Fintype Sym] {f : List Sym → List Sym} :
    ForNoComputable f ↔ InFPTIME f :=
  ⟨forNoComputable_imp_inFPTIME, corollary_1_fptime_completeness⟩

/-! ## 2. The "If" Direction of Theorem 4 (`two-ways-bijection.tex:19-26`) -/

/-- Reversibility of zero-garbage computation (`two-ways-bijection.tex:20`): if `t ∈ ForNo` computes
a bijection `f` with zero-garbage from `inReg` to `outReg`, then `-t ∈ ForNo` computes `f⁻¹` with
zero-garbage from `outReg` to `inReg`. -/
theorem ComputesZeroGarbage.inv_of_bijective {Reg Sym : Type*} [DecidableEq Reg] [Fintype Sym]
    {t : RawTerm Reg} {inReg outReg : Reg} {enc : Encoding Sym}
    {f : List Sym → List Sym} (ht : t.IsForNo) (hbij : Bijective f)
    (hcomp : ComputesZeroGarbage t inReg outReg enc f) :
    ComputesZeroGarbage t.inv outReg inReg enc (Equiv.ofBijective f hbij).symm := by
  let e := Equiv.ofBijective f hbij
  rw [computesZeroGarbage_iff]
  intro y
  let x := e.symm y
  have hfx : f x = y := e.apply_symm_apply y
  have hevalFwd : eval t (initInputState enc inReg x) = initInputState enc outReg y := by
    rw [← hfx]
    exact hcomp.eval_eq_initInputState x
  have hevalBwd : eval t.inv (initInputState enc outReg y) = initInputState enc inReg x := by
    rw [← hevalFwd]
    exact eval_inv_eval t ht.2.1 (initInputState enc inReg x)
  refine ⟨(initInputState enc inReg x).1, ?_, ?_, ?_⟩
  · rw [eval_iff, hevalBwd]
    exact Prod.ext rfl (initInputState_snd enc inReg x)
  · rw [initInputState_fst, Function.update_self]
  · intro z hz
    rw [initInputState_fst, Function.update_of_ne hz, emptyStore_apply]

/-- **"If" direction of Theorem 4 (`two-ways-bijection.tex:19-26`)**: if a bijection
$f : \mathrm{Sym}^* \to \mathrm{Sym}^*$ is computed by `ForNo` with zero-garbage, then $f$ is a
two-way bijection (both $f$ and $f^{-1}$ are `Honest` and in `FPTIME`). -/
theorem forno_zero_garbage_imp_two_way_bijection {Sym : Type*} [Fintype Sym]
    {f : List Sym → List Sym} (hbij : Bijective f) (hf : ForNoComputableZeroGarbage f) :
    IsTwoWayBijection f := by
  rw [forNoComputableZeroGarbage_iff] at hf
  rcases hf with ⟨t, inReg, outReg, enc, ht, hcomp⟩
  let e := Equiv.ofBijective f hbij
  have hcompInv : ComputesZeroGarbage t.inv outReg inReg enc e.symm :=
    hcomp.inv_of_bijective ht hbij
  have htInv : t.inv.IsForNo := (RawTerm.isForNo_inv_iff t).mpr ht
  have hfFP : InFPTIME f := theorem_3_forno_fptime_sound ht hcomp.computes
  have hgFP : InFPTIME e.symm := theorem_3_forno_fptime_sound htInv hcompInv.computes
  rw [isTwoWayBijection_iff,
    isTwoWayBijectionWrt_iff_inClass (fun _ ↦ InFPTIME.isPolyLengthBounded)]
  exact ⟨e.symm, e.left_inv, e.right_inv, hfFP, hgFP⟩

/-! ## 3. `COPY`, Bennett's Trick `B[T]`,
  and the "Only if" Direction (`two-ways-bijection.tex:28-43`)
-/

section RetractRenaming

private def embedStore (σ : ℕ → ℕ) (p : ℕ → Bool) (φ : Store ℕ) : Store ℕ :=
  fun z ↦ if p z then φ (σ z) else []

private theorem embedStore_apply_rho {ρ σ : ℕ → ℕ} {p : ℕ → Bool}
    (hσρ : ∀ r, σ (ρ r) = r) (hpρ : ∀ r, p (ρ r) = true) (φ : Store ℕ) (r : ℕ) :
    embedStore σ p φ (ρ r) = φ r := by
  simp [embedStore, hpρ r, hσρ r]

private theorem update_embedStore_rho {ρ σ : ℕ → ℕ} {p : ℕ → Bool}
    (hσρ : ∀ r, σ (ρ r) = r) (hpρ : ∀ r, p (ρ r) = true)
    (hρσ : ∀ z, p z = true → ρ (σ z) = z)
    (φ : Store ℕ) (r : ℕ) (s : Stack) :
    Function.update (embedStore σ p φ) (ρ r) s = embedStore σ p (Function.update φ r s) := by
  funext z
  by_cases hpz : p z = true
  · by_cases hzr : z = ρ r
    · subst hzr; simp [embedStore, hpρ r, hσρ r]
    · have hne : σ z ≠ r := fun h ↦ hzr (by rw [← hρσ z hpz, h])
      simp [embedStore, hpz, Function.update_of_ne hzr, Function.update_of_ne hne]
  · have hzr : z ≠ ρ r := fun h ↦ hpz (h ▸ hpρ r)
    simp [embedStore, hpz, Function.update_of_ne hzr]

private theorem evalLoop_mapRegs_retract_of_select {ρ σ : ℕ → ℕ} {p : ℕ → Bool}
    (bs : BodyList ℕ)
    (hsel : ∀ (i : ℕ) (φ : Store ℕ) (c : ℕ),
      eval ((bs.select i).mapRegs ρ) (embedStore σ p φ, c) =
        (embedStore σ p (eval (bs.select i) (φ, c)).1, (eval (bs.select i) (φ, c)).2))
    (drv : Stack) (φ : Store ℕ) (c : ℕ) :
    evalLoop (bs.mapRegs ρ) drv (embedStore σ p φ, c) =
      (embedStore σ p (evalLoop bs drv (φ, c)).1, (evalLoop bs drv (φ, c)).2) := by
  induction drv generalizing φ c with
  | nil => rw [evalLoop_nil, evalLoop_nil]
  | cons i tl ih =>
    rcases e1 : eval (bs.select i) (φ, c) with ⟨φ', c'⟩
    rw [evalLoop_cons, evalLoop_cons, bs.select_mapRegs, hsel i φ c, e1, ih φ' c']

mutual
  private theorem eval_mapRegs_retract {ρ σ : ℕ → ℕ} {p : ℕ → Bool}
      (hσρ : ∀ r, σ (ρ r) = r) (hpρ : ∀ r, p (ρ r) = true)
      (hρσ : ∀ z, p z = true → ρ (σ z) = z) :
      (t : RawTerm ℕ) → (φ : Store ℕ) → (c : ℕ) →
        eval (t.mapRegs ρ) (embedStore σ p φ, c) =
          (embedStore σ p (eval t (φ, c)).1, (eval t (φ, c)).2)
    | .skip, φ, c => by
        change eval .skip (embedStore σ p φ, c) = _
        rw [eval_skip, eval_skip]
    | .push n r, φ, c => by
        change eval (.push n (ρ r)) (embedStore σ p φ, c) = _
        rw [eval_push, eval_push, embedStore_apply_rho hσρ hpρ,
          update_embedStore_rho hσρ hpρ hρσ]
    | .pop n r, φ, c => by
        change eval (.pop n (ρ r)) (embedStore σ p φ, c) = _
        rw [eval_pop, eval_pop, embedStore_apply_rho hσρ hpρ,
          update_embedStore_rho hσρ hpρ hρσ]
    | .seq t₁ t₂, φ, c => by
        change eval (.seq (t₁.mapRegs ρ) (t₂.mapRegs ρ)) (embedStore σ p φ, c) = _
        rcases e1 : eval t₁ (φ, c) with ⟨φ', c'⟩
        rw [eval_seq, eval_seq, eval_mapRegs_retract hσρ hpρ hρσ t₁ φ c, e1,
          eval_mapRegs_retract hσρ hpρ hρσ t₂ φ' c']
    | .ifEq r n b, φ, c => by
        change eval (.ifEq (ρ r) n (b.mapRegs ρ)) (embedStore σ p φ, c) = _
        rw [eval_ifEq, eval_ifEq, embedStore_apply_rho hσρ hpρ]
        split_ifs
        · exact eval_mapRegs_retract hσρ hpρ hρσ b φ c
        · rfl
    | .normal vars b, φ, c => by
        change eval (.normal (vars.map ρ) (b.mapRegs ρ)) (embedStore σ p φ, c) = _
        rw [eval_normal, eval_normal]
        exact eval_mapRegs_retract hσρ hpρ hρσ b φ c
    | .forLoop r bs, φ, c => by
        change eval (.forLoop (ρ r) (bs.mapRegs ρ)) (embedStore σ p φ, c) = _
        rw [eval_forLoop, eval_forLoop]
        dsimp only
        rw [embedStore_apply_rho hσρ hpρ]
        exact evalLoop_mapRegs_retract_of_select bs
          (eval_select_mapRegs_retract hσρ hpρ hρσ bs) (φ r) φ c
    | .rofLoop r bs, φ, c => by
        change eval (.rofLoop (ρ r) (bs.mapRegs ρ)) (embedStore σ p φ, c) = _
        rw [eval_rofLoop, eval_rofLoop]
        dsimp only
        rw [embedStore_apply_rho hσρ hpρ]
        exact evalLoop_mapRegs_retract_of_select bs
          (eval_select_mapRegs_retract hσρ hpρ hρσ bs) (φ r).reverse φ c

  private theorem eval_select_mapRegs_retract {ρ σ : ℕ → ℕ} {p : ℕ → Bool}
      (hσρ : ∀ r, σ (ρ r) = r) (hpρ : ∀ r, p (ρ r) = true)
      (hρσ : ∀ z, p z = true → ρ (σ z) = z) :
      (bs : BodyList ℕ) → (i : ℕ) → (φ : Store ℕ) → (c : ℕ) →
        eval ((bs.select i).mapRegs ρ) (embedStore σ p φ, c) =
          (embedStore σ p (eval (bs.select i) (φ, c)).1, (eval (bs.select i) (φ, c)).2)
    | .single b, _, φ, c => eval_mapRegs_retract hσρ hpρ hρσ b φ c
    | .cons b _, 0, φ, c => eval_mapRegs_retract hσρ hpρ hρσ b φ c
    | .cons _ rest, j + 1, φ, c => eval_select_mapRegs_retract hσρ hpρ hρσ rest j φ c
end

/-- Rename a `ForNo` term computing `f` on register `0` into one on even registers (`in = out = 0`)
that never touches register `1`. -/
private theorem exists_forNo_on_reg0_avoiding_reg1 {Sym : Type*} [Fintype Sym]
    (enc : Encoding Sym) {f : List Sym → List Sym} (hf : InFPTIME f) :
    ∃ t : RawTerm ℕ, t.IsForNo ∧ ¬ t.occurs 1 ∧ Computes t 0 0 enc f := by
  rw [inFPTIME_iff] at hf
  rcases hf with ⟨M, poly, hcompM⟩
  let t₀ := compileTM M poly enc
  have ht₀ : t₀.IsForNo := compileTM_isForNo M poly enc
  have hc₀ : Computes t₀ 0 0 enc f := compileTM_computes M poly enc hcompM
  let ρ : ℕ → ℕ := fun r ↦ 2 * r
  let σ : ℕ → ℕ := fun z ↦ z / 2
  let p : ℕ → Bool := fun z ↦ z % 2 == 0
  have hρInj : Injective ρ := fun _ _ h ↦ by dsimp only [ρ] at h; omega
  have hσρ : ∀ r, σ (ρ r) = r := fun r ↦ by dsimp only [ρ, σ]; omega
  have hpρ : ∀ r, p (ρ r) = true := fun r ↦ by simp [p, ρ]
  have hρσ : ∀ z, p z = true → ρ (σ z) = z := fun z hz ↦ by
    have hm : z % 2 = 0 := beq_iff_eq.mp hz
    dsimp only [ρ, σ]; omega
  refine ⟨t₀.mapRegs ρ, ht₀.mapRegs hρInj,
    RawTerm.not_occurs_mapRegs t₀ (fun r _ h ↦ by dsimp only [ρ] at h; omega), ?_⟩
  rw [computes_iff]
  intro w
  rcases (computes_iff.mp hc₀) w with ⟨φ, heval, hout⟩
  have hevalEq : eval t₀ (initInputState enc 0 w) = (φ, 0) := (eval_iff t₀).mp heval
  have hembInit :
      (embedStore σ p (initInputState enc 0 w).1, 0) = initInputState enc 0 w := by
    refine Prod.ext ?_ (initInputState_snd enc 0 w).symm
    rw [initInputState_fst]
    funext z
    by_cases hz0 : z = 0
    · subst hz0; simp [embedStore, p, σ]
    · by_cases hpz : p z = true
      · have hσne : σ z ≠ 0 := by
          intro h0
          have := hρσ z hpz
          rw [h0] at this
          exact hz0 this.symm
        simp [embedStore, hpz, Function.update_of_ne hσne, Function.update_of_ne hz0]
      · simp [embedStore, hpz, Function.update_of_ne hz0]
  have hretract := eval_mapRegs_retract hσρ hpρ hρσ t₀ (initInputState enc 0 w).1 0
  have hinit0 : ((initInputState enc 0 w).1, 0) = initInputState enc 0 w :=
    Prod.ext rfl (initInputState_snd enc 0 w).symm
  rw [hembInit, hinit0, hevalEq] at hretract
  refine ⟨embedStore σ p φ, (eval_iff _).mpr hretract, ?_⟩
  change embedStore σ p φ (ρ 0) = encodeWord enc (f w)
  rw [embedStore_apply_rho hσρ hpρ, hout]

/-- Rename a `ForNo` term computing `g` on register `0` into one on odd registers (`in = out = 1`)
that never touches register `0`. -/
private theorem exists_forNo_on_reg1_avoiding_reg0 {Sym : Type*} [Fintype Sym]
    (enc : Encoding Sym) {g : List Sym → List Sym} (hg : InFPTIME g) :
    ∃ t : RawTerm ℕ, t.IsForNo ∧ ¬ t.occurs 0 ∧ Computes t 1 1 enc g := by
  rw [inFPTIME_iff] at hg
  rcases hg with ⟨M, poly, hcompM⟩
  let t₀ := compileTM M poly enc
  have ht₀ : t₀.IsForNo := compileTM_isForNo M poly enc
  have hc₀ : Computes t₀ 0 0 enc g := compileTM_computes M poly enc hcompM
  let ρ : ℕ → ℕ := fun r ↦ 2 * r + 1
  let σ : ℕ → ℕ := fun z ↦ z / 2
  let p : ℕ → Bool := fun z ↦ z % 2 == 1
  have hρInj : Injective ρ := fun _ _ h ↦ by dsimp only [ρ] at h; omega
  have hσρ : ∀ r, σ (ρ r) = r := fun r ↦ by dsimp only [ρ, σ]; omega
  have hpρ : ∀ r, p (ρ r) = true := fun r ↦ by
    simp only [p, ρ, beq_iff_eq]; omega
  have hρσ : ∀ z, p z = true → ρ (σ z) = z := fun z hz ↦ by
    have hm : z % 2 = 1 := beq_iff_eq.mp hz
    dsimp only [ρ, σ]; omega
  refine ⟨t₀.mapRegs ρ, ht₀.mapRegs hρInj,
    RawTerm.not_occurs_mapRegs t₀ (fun r _ h ↦ by dsimp only [ρ] at h; omega), ?_⟩
  rw [computes_iff]
  intro w
  rcases (computes_iff.mp hc₀) w with ⟨φ, heval, hout⟩
  have hevalEq : eval t₀ (initInputState enc 0 w) = (φ, 0) := (eval_iff t₀).mp heval
  have hembInit :
      (embedStore σ p (initInputState enc 0 w).1, 0) = initInputState enc 1 w := by
    refine Prod.ext ?_ (initInputState_snd enc 1 w).symm
    rw [initInputState_fst, initInputState_fst]
    funext z
    by_cases hz1 : z = 1
    · subst hz1; simp [embedStore, p, σ]
    · by_cases hpz : p z = true
      · have hσne : σ z ≠ 0 := by
          intro h0
          have := hρσ z hpz
          rw [h0] at this
          exact hz1 this.symm
        simp [embedStore, hpz, Function.update_of_ne hσne, Function.update_of_ne hz1]
      · simp [embedStore, hpz, Function.update_of_ne hz1]
  have hretract := eval_mapRegs_retract hσρ hpρ hρσ t₀ (initInputState enc 0 w).1 0
  have hinit0 : ((initInputState enc 0 w).1, 0) = initInputState enc 0 w :=
    Prod.ext rfl (initInputState_snd enc 0 w).symm
  rw [hembInit, hinit0, hevalEq] at hretract
  refine ⟨embedStore σ p φ, (eval_iff _).mpr hretract, ?_⟩
  change embedStore σ p φ (ρ 0) = encodeWord enc (g w)
  rw [embedStore_apply_rho hσρ hpρ, hout]

end RetractRenaming

/-- Section 5 `COPY(src; dst)` term (`two-ways-bijection.tex:41`):
`NORMAL src { ROF src { PUSH[0] dst } ... { PUSH[Ns - 1] dst } { SKIP } }`. -/
@[expose]
def copyWordTerm (Ns src dst : ℕ) : RawTerm ℕ :=
  .normal [src] (.rofLoop src (bodyListRange Ns (fun i ↦ .push i dst) .skip))

/-- `copyWordTerm Ns src dst` belongs to `ForNo` whenever `src ≠ dst`. -/
theorem copyWordTerm_isForNo (Ns : ℕ) {src dst : ℕ} (hsd : src ≠ dst) :
    (copyWordTerm Ns src dst).IsForNo := by
  have hnw : ¬ (bodyListRange Ns (fun i ↦ RawTerm.push i dst) .skip).writes src :=
    bodyListRange_not_writes Ns src (fun i ↦ .push i dst) .skip (fun _ _ ↦ hsd.symm) id
  refine RawTerm.IsForNo.normal (by simp)
    (bodyListRange_isSafe Ns _ .skip (fun _ _ ↦ trivial) trivial)
    ⟨hnw, bodyListRange_provisoReadOnlyLead Ns _ .skip (fun _ _ ↦ trivial) trivial⟩
    ⟨?_, .head _, bodyListRange_leadsOnlyIn Ns [src] _ .skip (fun _ _ ↦ trivial) trivial⟩
  intro y hy
  rcases List.mem_singleton.mp hy with rfl
  exact hnw

/-- Bennett's trick $B[T] = T \mathbin{;} \mathrm{COPY}(\mathrm{src}; \mathrm{dst}) \mathbin{;} -T$
(`two-ways-bijection.tex:38`). -/
@[expose]
def bennettTerm (Ns : ℕ) (t : RawTerm ℕ) (src dst : ℕ) : RawTerm ℕ :=
  .seq t (.seq (copyWordTerm Ns src dst) t.inv)

/-- `bennettTerm Ns t src dst` belongs to `ForNo` whenever `t ∈ ForNo` and `src ≠ dst`. -/
theorem bennettTerm_isForNo (Ns : ℕ) {t : RawTerm ℕ} {src dst : ℕ}
    (ht : t.IsForNo) (hsd : src ≠ dst) :
    (bennettTerm Ns t src dst).IsForNo :=
  ht.seq ((copyWordTerm_isForNo Ns hsd).seq ((RawTerm.isForNo_inv_iff t).mpr ht))

/-- Evaluation of Bennett's trick $B[T]$ (`two-ways-bijection.tex:39-40`): if `t ∈ ForNo` does not
mention `dst` (`src ≠ dst`) and evaluates `(∅[src → ⟪u⟫], 0)` to a sound state `(τ, 0)` with
`τ src = ⟪v⟫`, then `B[T]` evaluates `(∅[src → ⟪u⟫], 0)` to `(∅[src → ⟪u⟫, dst → ⟪v⟫], 0)` with
zero remaining garbage. -/
theorem eval_bennettTerm {Sym : Type*} [Fintype Sym] (enc : Encoding Sym)
    {t : RawTerm ℕ} {src dst : ℕ} (ht : t.IsForNo) (hsd : src ≠ dst) (hno : ¬ t.occurs dst)
    (u v : List Sym) {τ : Store ℕ}
    (heval : eval t (initInputState enc src u) = (τ, 0))
    (hout : τ src = encodeWord enc v) :
    eval (bennettTerm (Fintype.card Sym) t src dst) (initInputState enc src u) =
      (Function.update (initInputState enc src u).1 dst (encodeWord enc v), 0) := by
  let Ns := Fintype.card Sym
  have hτdst : τ dst = [] := by
    have hro := eval_readOnly t (mt (RawTerm.writes_imp_occurs t) hno) (initInputState enc src u)
    rw [heval] at hro
    dsimp only at hro
    rw [hro, initInputState_fst, Function.update_of_ne hsd.symm, emptyStore_apply]
  have hvRevLt : ∀ i ∈ (encodeWord enc v).reverse, i < Ns :=
    fun i hi ↦ mem_encodeWord_lt enc (List.mem_reverse.mp hi)
  have hcopy :
      eval (copyWordTerm Ns src dst) (τ, 0) =
        (Function.update τ dst (encodeWord enc v), 0) := by
    rw [copyWordTerm, eval_normal, eval_rofLoop]
    dsimp only
    rw [hout, evalLoop_copy_push Ns dst (encodeWord enc v).reverse hvRevLt τ,
      List.reverse_reverse, hτdst, List.append_nil]
  let τ' := Function.update τ dst (encodeWord enc v)
  have hinvOrig : eval t.inv (τ, 0) = initInputState enc src u := by
    rw [← heval]
    exact eval_inv_eval t ht.2.1 (initInputState enc src u)
  have hnoInv : ¬ t.inv.occurs dst := mt (RawTerm.occurs_inv_iff t dst).mp hno
  have hagree : ∀ z, t.inv.occurs z → τ z = τ' z := by
    intro z hz
    have hzd : z ≠ dst := fun h ↦ hnoInv (h ▸ hz)
    simp [τ', Function.update_of_ne hzd]
  rcases eval_frame (c := 0) hagree with ⟨herrEq, hoccEq, hnonOccEq⟩
  rw [hinvOrig, initInputState_snd] at herrEq
  rw [bennettTerm, eval_seq, eval_seq, heval, hcopy]
  refine Prod.ext (funext fun z ↦ ?_) herrEq.symm
  by_cases hzd : z = dst
  · subst hzd
    rw [hnonOccEq z hnoInv]
    simp [τ']
  · dsimp only
    rw [Function.update_of_ne hzd]
    by_cases hzOcc : t.inv.occurs z
    · have h1 := (hoccEq z hzOcc).symm
      rw [hinvOrig] at h1
      exact h1
    · rw [hnonOccEq z hzOcc]
      have hnoT : ¬ t.occurs z := mt (RawTerm.occurs_inv_iff t z).mpr hzOcc
      have hro := eval_readOnly t (mt (RawTerm.writes_imp_occurs t) hnoT)
        (initInputState enc src u)
      rw [heval] at hro
      simpa [Function.update_of_ne hzd, τ'] using hro

/-- Section 5 zero-garbage reversible composition $R_f = B[T_f] \mathbin{;} -B[T_{f^{-1}}]$
(`two-ways-bijection.tex:43` and `forno-two-way-schema-prova.tex`). -/
@[expose]
def zeroGarbageBijectionTerm (Ns : ℕ) (tfEven tgOdd : RawTerm ℕ) : RawTerm ℕ :=
  .seq (bennettTerm Ns tfEven 0 1) (bennettTerm Ns tgOdd 1 0).inv

/-- `zeroGarbageBijectionTerm Ns tfEven tgOdd` belongs to `ForNo`. -/
theorem zeroGarbageBijectionTerm_isForNo (Ns : ℕ) {tfEven tgOdd : RawTerm ℕ}
    (hf : tfEven.IsForNo) (hg : tgOdd.IsForNo) :
    (zeroGarbageBijectionTerm Ns tfEven tgOdd).IsForNo :=
  (bennettTerm_isForNo Ns hf (by decide)).seq
    ((RawTerm.isForNo_inv_iff _).mpr (bennettTerm_isForNo Ns hg (by decide)))

/-- **"Only if" direction of Theorem 4 (`two-ways-bijection.tex:28-43`, `Fig. 3`)**: every two-way
bijection $f : \mathrm{Sym}^* \to \mathrm{Sym}^*$ is computable in `ForNo` with zero-garbage. -/
theorem two_way_bijection_imp_forno_zero_garbage {Sym : Type*} [Fintype Sym]
    {f : List Sym → List Sym} (hf : IsTwoWayBijection f) :
    ForNoComputableZeroGarbage f := by
  rw [isTwoWayBijection_iff] at hf
  rcases hf with ⟨g, hL, _hR, _hHonF, _hHonG, hfFP, hgFP⟩
  let enc : Encoding Sym := Fintype.equivFin Sym
  let Ns := Fintype.card Sym
  rcases exists_forNo_on_reg0_avoiding_reg1 enc hfFP with ⟨tfEven, htf, hno1, hcompF⟩
  rcases exists_forNo_on_reg1_avoiding_reg0 enc hgFP with ⟨tgOdd, htg, hno0, hcompG⟩
  let Rf := zeroGarbageBijectionTerm Ns tfEven tgOdd
  rw [forNoComputableZeroGarbage_iff]
  refine ⟨Rf, 0, 1, enc, zeroGarbageBijectionTerm_isForNo Ns htf htg, ?_⟩
  rw [computesZeroGarbage_iff]
  intro x
  rcases (computes_iff.mp hcompF) x with ⟨τ, hevalF, houtF⟩
  rcases (computes_iff.mp hcompG) (f x) with ⟨ω, hevalG, houtG⟩
  rw [hL x] at houtG
  have hbF := eval_bennettTerm enc htf (by decide : (0 : ℕ) ≠ 1) hno1 x (f x)
    ((eval_iff tfEven).mp hevalF) houtF
  have hbG := eval_bennettTerm enc htg (by decide : (1 : ℕ) ≠ 0) hno0 (f x) x
    ((eval_iff tgOdd).mp hevalG) houtG
  have hstoreEq :
      Function.update (initInputState enc 0 x).1 1 (encodeWord enc (f x)) =
        Function.update (initInputState enc 1 (f x)).1 0 (encodeWord enc x) := by
    rw [initInputState_fst, initInputState_fst]
    funext z
    by_cases hz0 : z = 0
    · subst hz0; simp
    · by_cases hz1 : z = 1
      · subst hz1; simp
      · simp [Function.update_of_ne hz0, Function.update_of_ne hz1]
  have hbGinv :
      eval (bennettTerm Ns tgOdd 1 0).inv
          (Function.update (initInputState enc 0 x).1 1 (encodeWord enc (f x)), 0) =
        initInputState enc 1 (f x) := by
    rw [hstoreEq, ← hbG]
    exact eval_inv_eval (bennettTerm Ns tgOdd 1 0)
      (bennettTerm_isForNo Ns htg (by decide)).2.1 (initInputState enc 1 (f x))
  have hRf : eval Rf (initInputState enc 0 x) = initInputState enc 1 (f x) := by
    dsimp only [Rf, zeroGarbageBijectionTerm]
    rw [eval_seq, hbF, hbGinv]
  refine ⟨(initInputState enc 1 (f x)).1, ?_, ?_, ?_⟩
  · rw [eval_iff, hRf]
    exact Prod.ext rfl (initInputState_snd enc 1 (f x))
  · rw [initInputState_fst, Function.update_self]
  · intro y hy
    rw [initInputState_fst, Function.update_of_ne hy, emptyStore_apply]

/-- **Theorem 4 (`theorem:forno_characterize_two-way`, `two-ways-bijection.tex:14-16`)**:
a bijection $f : \mathrm{Sym}^* \to \mathrm{Sym}^*$ is a two-way bijection if and only if `ForNo`
computes $f$ with zero-garbage. -/
theorem theorem_4_forno_characterizes_two_way_bijection {Sym : Type*} [Fintype Sym]
    {f : List Sym → List Sym} (hbij : Bijective f) :
    IsTwoWayBijection f ↔ ForNoComputableZeroGarbage f :=
  ⟨two_way_bijection_imp_forno_zero_garbage, forno_zero_garbage_imp_two_way_bijection hbij⟩

/-! ## 4. Non-Degenerate Intended-Domain Joint Non-Vacuity Witness (`bitReverseNot` on `List Bool`)
-/

/-- Non-trivial bit-complementing word reversal $w \mapsto (\neg w)^R$ on `List Bool`. -/
@[expose]
def bitReverseNot (w : List Bool) : List Bool :=
  (w.map Bool.not).reverse

/-- `bitReverseNot` is an involution on `List Bool`. -/
theorem bitReverseNot_involutive : Involutive bitReverseNot := by
  intro w
  simp [bitReverseNot, List.map_reverse, List.map_map, Function.comp_def]

/-- `bitReverseNot` is bijective on `List Bool`. -/
theorem bitReverseNot_bijective : Bijective bitReverseNot :=
  bitReverseNot_involutive.bijective

/-- `bitReverseNot` is non-trivial (`bitReverseNot [true, true, false] ≠ [true, true, false]`). -/
theorem bitReverseNot_nontrivial :
    bitReverseNot [true, true, false] = [true, false, false] ∧
      bitReverseNot [true, true, false] ≠ [true, true, false] := by
  decide

/-- Concrete zero-garbage `ForNo` program computing `bitReverseNot` from register `0` to register
`1` under `boolEnc`:
`NORMAL 0 { FOR 0 { PUSH[1] 1 } { PUSH[0] 1 } } ; NORMAL 1 { ROF 1 { POP[1] 0 } { POP[0] 0 } }`. -/
@[expose]
def bitReverseNotTerm : RawTerm ℕ :=
  .seq
    (.normal [0] (.forLoop 0 (.cons (.push 1 1) (.single (.push 0 1)))))
    (.normal [1] (.rofLoop 1 (.cons (.pop 1 0) (.single (.pop 0 0)))))

/-- `bitReverseNotTerm` belongs to `ForNo`. -/
theorem bitReverseNotTerm_isForNo : bitReverseNotTerm.IsForNo := by
  have hw0 : ¬ (BodyList.cons (.push 1 1) (.single (.push 0 1))).writes (0 : ℕ) := by
    rintro (h | h) <;> cases h
  have hw1 : ¬ (BodyList.cons (.pop 1 0) (.single (.pop 0 0))).writes (1 : ℕ) := by
    rintro (h | h) <;> cases h
  refine (RawTerm.IsForNo.normal (vars := [0])
    (body := .forLoop 0 (.cons (.push 1 1) (.single (.push 0 1))))
    (by simp) ⟨trivial, trivial⟩ ⟨hw0, trivial, trivial⟩
    ⟨fun y hy ↦ by rcases List.mem_singleton.mp hy with rfl; exact hw0,
      .head _, trivial, trivial⟩).seq
    (RawTerm.IsForNo.normal (vars := [1])
      (body := .rofLoop 1 (.cons (.pop 1 0) (.single (.pop 0 0))))
      (by simp) ⟨trivial, trivial⟩ ⟨hw1, trivial, trivial⟩
      ⟨fun y hy ↦ by rcases List.mem_singleton.mp hy with rfl; exact hw1,
        .head _, trivial, trivial⟩)

/-- Canonical bit encoding `false ↦ 0`, `true ↦ 1` into `Fin (Fintype.card Bool)`. -/
@[expose]
def boolEnc : Encoding Bool where
  toFun b := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  invFun i := i.val == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by
    rcases i with ⟨_ | _ | n, hi'⟩
    · rfl
    · rfl
    · change n + 2 < 2 at hi'; omega

/-- Joint intended-domain non-vacuity witness: `bitReverseNot` is a non-trivial bijection on
`List Bool` computed with zero-garbage by `bitReverseNotTerm ∈ ForNo`, and satisfies both
`ForNoComputableZeroGarbage` and `IsTwoWayBijection`. -/
theorem bitReverseNot_twoWayBijection_and_forNoZeroGarbage :
    Bijective bitReverseNot ∧
      bitReverseNot [true, true, false] ≠ [true, true, false] ∧
      bitReverseNotTerm.IsForNo ∧
      ComputesZeroGarbage bitReverseNotTerm 0 1 boolEnc bitReverseNot ∧
      ForNoComputableZeroGarbage bitReverseNot ∧
      IsTwoWayBijection bitReverseNot := by
  have hcomp : ComputesZeroGarbage bitReverseNotTerm 0 1 boolEnc bitReverseNot := by
    rw [computesZeroGarbage_iff]
    intro w
    let bs₁ : BodyList ℕ := .cons (.push 1 1) (.single (.push 0 1))
    let bs₂ : BodyList ℕ := .cons (.pop 1 0) (.single (.pop 0 0))
    have hloop1 : ∀ (l : List Bool) (φ : Store ℕ),
        evalLoop bs₁ (encodeWord boolEnc l) (φ, 0) =
          (Function.update φ 1 (encodeWord boolEnc (bitReverseNot l) ++ φ 1), 0) := by
      intro l
      induction l with
      | nil =>
        intro φ
        rw [encodeWord_nil, evalLoop_nil]
        refine Prod.ext (funext fun z ↦ ?_) rfl
        by_cases hz : z = 1
        · subst hz; simp [bitReverseNot]
        · simp [Function.update_of_ne hz]
      | cons b tl ih =>
        intro φ
        rw [encodeWord_cons, evalLoop_cons]
        cases b
        · change evalLoop bs₁ (encodeWord boolEnc tl)
            (eval (.push 1 1) (φ, 0)) = _
          rw [eval_push, pushOp_zero, ih]
          refine Prod.ext (funext fun z ↦ ?_) rfl
          by_cases hz : z = 1
          · subst hz
            dsimp only
            simp only [Function.update_self, bitReverseNot, List.map_cons, Bool.not_false,
              List.reverse_cons, encodeWord_append, encodeWord_cons, encodeWord_nil,
              List.append_assoc, List.cons_append, List.nil_append]
            rfl
          · simp [Function.update_of_ne hz]
        · change evalLoop bs₁ (encodeWord boolEnc tl)
            (eval (.push 0 1) (φ, 0)) = _
          rw [eval_push, pushOp_zero, ih]
          refine Prod.ext (funext fun z ↦ ?_) rfl
          by_cases hz : z = 1
          · subst hz
            dsimp only
            simp only [Function.update_self, bitReverseNot, List.map_cons, Bool.not_true,
              List.reverse_cons, encodeWord_append, encodeWord_cons, encodeWord_nil,
              List.append_assoc, List.cons_append, List.nil_append]
            rfl
          · simp [Function.update_of_ne hz]
    have hrevMap : ∀ l : List Bool,
        (encodeWord boolEnc (bitReverseNot l)).reverse =
          l.map fun b ↦ if b then 0 else 1 := by
      intro l
      induction l with
      | nil => rfl
      | cons b tl ih =>
        cases b
        · simp only [bitReverseNot, List.map_cons, Bool.not_false, List.reverse_cons,
            encodeWord_append, encodeWord_cons, encodeWord_nil, List.reverse_append,
            List.reverse_nil, List.nil_append, List.cons_append, ← ih, Bool.false_eq_true,
            ↓reduceIte]
          rfl
        · simp only [bitReverseNot, List.map_cons, Bool.not_true, List.reverse_cons,
            encodeWord_append, encodeWord_cons, encodeWord_nil, List.reverse_append,
            List.reverse_nil, List.nil_append, List.cons_append, ← ih, ↓reduceIte]
          rfl
    have hloop2 : ∀ (l : List Bool) (φ : Store ℕ),
        φ 0 = encodeWord boolEnc l →
        evalLoop bs₂ (l.map fun b ↦ if b then 0 else 1) (φ, 0) =
          (Function.update φ 0 [], 0) := by
      intro l
      induction l with
      | nil =>
        intro φ hφ0
        rw [List.map_nil, evalLoop_nil]
        refine Prod.ext (funext fun z ↦ ?_) rfl
        by_cases hz : z = 0
        · subst hz; dsimp only; rw [Function.update_self, hφ0, encodeWord_nil]
        · simp [Function.update_of_ne hz]
      | cons b tl ih =>
        intro φ hφ0
        cases b
        · simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, evalLoop_cons]
          change evalLoop bs₂ (tl.map fun b ↦ if b then 0 else 1)
            (eval (.pop 0 0) (φ, 0)) = _
          have h0 : φ 0 = 0 :: encodeWord boolEnc tl := by
            rw [hφ0, encodeWord_cons]; rfl
          rw [eval_pop, h0, popOp_cons_self_zero, ih _ (Function.update_self 0 _ φ)]
          simp
        · simp only [List.map_cons, ↓reduceIte, evalLoop_cons]
          change evalLoop bs₂ (tl.map fun b ↦ if b then 0 else 1)
            (eval (.pop 1 0) (φ, 0)) = _
          have h0 : φ 0 = 1 :: encodeWord boolEnc tl := by
            rw [hφ0, encodeWord_cons]; rfl
          rw [eval_pop, h0, popOp_cons_self_zero, ih _ (Function.update_self 0 _ φ)]
          simp
    let φ₀ := (initInputState boolEnc 0 w).1
    have hinit : initInputState boolEnc 0 w = (φ₀, 0) :=
      Prod.ext rfl (initInputState_snd boolEnc 0 w).symm
    have hφ₀0 : φ₀ 0 = encodeWord boolEnc w := by
      simp [φ₀, initInputState_fst]
    have hφ₀1 : φ₀ 1 = [] := by
      simp [φ₀, initInputState_fst]
    have hev : eval bitReverseNotTerm (initInputState boolEnc 0 w) =
        initInputState boolEnc 1 (bitReverseNot w) := by
      rw [hinit, bitReverseNotTerm, eval_seq, eval_normal, eval_normal, eval_forLoop]
      dsimp only
      rw [hφ₀0, hloop1 w φ₀, hφ₀1, List.append_nil]
      set φ₁ := Function.update φ₀ 1 (encodeWord boolEnc (bitReverseNot w))
      rw [eval_rofLoop]
      dsimp only
      have hφ₁1 : φ₁ 1 = encodeWord boolEnc (bitReverseNot w) := Function.update_self _ _ _
      have hφ₁0 : φ₁ 0 = encodeWord boolEnc w := by simp [φ₁, hφ₀0]
      rw [hφ₁1, hrevMap w, hloop2 w φ₁ hφ₁0]
      refine Prod.ext (funext fun z ↦ ?_) (initInputState_snd boolEnc 1 (bitReverseNot w)).symm
      rw [initInputState_fst]
      by_cases hz0 : z = 0
      · subst hz0; simp
      · by_cases hz1 : z = 1
        · subst hz1; simp [φ₁]
        · simp [φ₁, φ₀, initInputState_fst, Function.update_of_ne hz0, Function.update_of_ne hz1]
    refine ⟨(initInputState boolEnc 1 (bitReverseNot w)).1, ?_, ?_, ?_⟩
    · rw [eval_iff, hev]
      exact Prod.ext rfl (initInputState_snd boolEnc 1 (bitReverseNot w))
    · rw [initInputState_fst, Function.update_self]
    · intro y hy
      rw [initInputState_fst, Function.update_of_ne hy, emptyStore_apply]
  have hzg : ForNoComputableZeroGarbage bitReverseNot :=
    forNoComputableZeroGarbage_iff.mpr
      ⟨bitReverseNotTerm, 0, 1, boolEnc, bitReverseNotTerm_isForNo, hcomp⟩
  exact ⟨bitReverseNot_bijective, bitReverseNot_nontrivial.2, bitReverseNotTerm_isForNo, hcomp,
    hzg, forno_zero_garbage_imp_two_way_bijection bitReverseNot_bijective hzg⟩

end Papers.arxiv_2506_03382
