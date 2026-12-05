module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.ThresholdCircuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reversible 8-Step Group-Shift Identity for `UniformTC1`

Proves the 8-step reversible group-shift identity `addLayer_eight_step` over `ZMod (2^B)` for
`LayeredThresholdCircuit`, showing that four recursive calls to layer `ℓ` plus shift-table
updates compute layer `ℓ + 1` cleanly into the target registers while restoring all lower
catalytic registers.
-/

public section

namespace Papers.arxiv_2512_09374

section GroupShiftIdentity
/-! ### Disjointness & Exact 8-Step Algebraic Identity -/

private theorem block_disjoint {k₁ k₂ B : ℕ} (hne : k₁ ≠ k₂) :
    B * k₁ + B ≤ B * k₂ ∨ B * k₂ + B ≤ B * k₁ := by
  rcases lt_or_gt_of_ne hne with h | h
  · left; calc B * k₁ + B = B * (k₁ + 1) := by ring
      _ ≤ B * k₂ := Nat.mul_le_mul_left B h
  · right; calc B * k₂ + B = B * (k₂ + 1) := by ring
      _ ≤ B * k₁ := Nat.mul_le_mul_left B h

private theorem sAddr_ne_tAddr {W M ℓ₁ r₁ ℓ₂ r₂ u : ℕ} (hu : u < M) :
    1 + (ℓ₁ * W + r₁) * (M + 1) ≠ 1 + (ℓ₂ * W + r₂) * (M + 1) + 1 + u := by
  intro heq
  have h1 : (ℓ₁ * W + r₁) * (M + 1) = (ℓ₂ * W + r₂) * (M + 1) + (u + 1) := by omega
  have hmod := congrArg (· % (M + 1)) h1
  rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod
  omega

private theorem sAddr_inj {W M ℓ₁ r₁ ℓ₂ r₂ : ℕ} (hr₁ : r₁ < W) (hr₂ : r₂ < W)
    (heq : 1 + (ℓ₁ * W + r₁) * (M + 1) = 1 + (ℓ₂ * W + r₂) * (M + 1)) :
    ℓ₁ = ℓ₂ ∧ r₁ = r₂ := by
  have h1 : ℓ₁ * W + r₁ = ℓ₂ * W + r₂ :=
    Nat.eq_of_mul_eq_mul_right (show 0 < M + 1 by omega) (by omega)
  have h1' : W * ℓ₁ + r₁ = W * ℓ₂ + r₂ := by rw [mul_comm W ℓ₁, mul_comm W ℓ₂]; exact h1
  have hq := congrArg (· / W) h1'
  have hr := congrArg (· % W) h1'
  have hW : 0 < W := by omega
  rw [Nat.mul_add_div hW, Nat.mul_add_div hW, Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂] at hq
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hr
  omega

private theorem tAddr_inj {W M ℓ₁ r₁ u₁ ℓ₂ r₂ u₂ : ℕ}
    (hr₁ : r₁ < W) (hr₂ : r₂ < W) (hu₁ : u₁ < M) (hu₂ : u₂ < M)
    (heq : 1 + (ℓ₁ * W + r₁) * (M + 1) + 1 + u₁ = 1 + (ℓ₂ * W + r₂) * (M + 1) + 1 + u₂) :
    ℓ₁ = ℓ₂ ∧ r₁ = r₂ ∧ u₁ = u₂ := by
  have h1 : (M + 1) * (ℓ₁ * W + r₁) + (u₁ + 1) = (M + 1) * (ℓ₂ * W + r₂) + (u₂ + 1) := by
    rw [mul_comm (M + 1), mul_comm (M + 1)]; omega
  have hM : 0 < M + 1 := Nat.succ_pos M
  have hq := congrArg (· / (M + 1)) h1
  have hr := congrArg (· % (M + 1)) h1
  rw [Nat.mul_add_div hM, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega),
    Nat.div_eq_of_lt (by omega)] at hq
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hr
  have hlr : ℓ₁ = ℓ₂ ∧ r₁ = r₂ := sAddr_inj (M := M) hr₁ hr₂ (by
    have : ℓ₁ * W + r₁ = ℓ₂ * W + r₂ := by omega
    rw [this])
  exact ⟨hlr.1, hlr.2, by omega⟩

private theorem sAddr_ne_zero (W M ℓ r : ℕ) : 0 ≠ 1 + (ℓ * W + r) * (M + 1) := by omega
private theorem tAddr_ne_zero (W M ℓ r u : ℕ) : 0 ≠ 1 + (ℓ * W + r) * (M + 1) + 1 + u := by omega

private theorem foldl_addReg_eval {catLen m B : ℕ} (addr : Fin m → ℕ) (delta : Fin m → ℕ)
    (τ : Fin catLen → Bool) (hvalid : ∀ i, addr i + B ≤ catLen)
    (hdisj : ∀ i j : Fin m, i ≠ j → addr i + B ≤ addr j ∨ addr j + B ≤ addr i) :
    (∀ i, readReg (Fin.foldl m (fun t k => addReg t (addr k) B (delta k)) τ) (addr i) B =
        (readReg τ (addr i) B + delta i) % 2 ^ B) ∧
    (∀ b, (∀ i, addr i + B ≤ b ∨ b + B ≤ addr i) →
      readReg (Fin.foldl m (fun t k => addReg t (addr k) B (delta k)) τ) b B = readReg τ b B) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ m),
      let tK := Fin.foldl k (fun t (i : Fin k) =>
        addReg t (addr ⟨i.val, by omega⟩) B (delta ⟨i.val, by omega⟩)) τ
      (∀ i : Fin m, i.val < k → readReg tK (addr i) B = (readReg τ (addr i) B + delta i) % 2 ^ B) ∧
      (∀ i : Fin m, k ≤ i.val → readReg tK (addr i) B = readReg τ (addr i) B) ∧
      (∀ b, (∀ i : Fin m, addr i + B ≤ b ∨ b + B ≤ addr i) → readReg tK b B = readReg τ b B) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have hfold : Fin.foldl (k + 1) (fun t (i : Fin (k + 1)) =>
            addReg t (addr ⟨i.val, by omega⟩) B (delta ⟨i.val, by omega⟩)) τ =
          addReg (Fin.foldl k (fun t (i : Fin k) =>
            addReg t (addr ⟨i.val, by omega⟩) B (delta ⟨i.val, by omega⟩)) τ)
            (addr ⟨k, by omega⟩) B (delta ⟨k, by omega⟩) := by
        rw [Fin.foldl_succ_last]; rfl
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun b hb => ?_⟩
      · rw [hfold]
        by_cases hik : i.val = k
        · have heq : i = ⟨k, by omega⟩ := Fin.ext hik
          rw [heq, readReg_addReg _ (hvalid _), h2 _ le_rfl]
        · have hne : (⟨k, by omega⟩ : Fin m) ≠ i := fun h => hik (congrArg Fin.val h).symm
          rw [readReg_addReg_disjoint _ (hdisj _ _ hne), h1 i (by omega)]
      · rw [hfold]
        have hne : (⟨k, by omega⟩ : Fin m) ≠ i := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [readReg_addReg_disjoint _ (hdisj _ _ hne), h2 i (by omega)]
      · rw [hfold, readReg_addReg_disjoint _ (hb ⟨k, by omega⟩), h3 b hb]
  obtain ⟨h1, _, h3⟩ := hgen m le_rfl
  exact ⟨fun i => h1 i i.isLt, h3⟩

private theorem foldl_addReg_bit {catLen m B : ℕ} (addr : Fin m → ℕ) (delta : Fin m → ℕ)
    (τ : Fin catLen → Bool) (pos : Fin catLen)
    (hout : ∀ i : Fin m, ¬ (addr i ≤ pos.val ∧ pos.val < addr i + B)) :
    Fin.foldl m (fun t k => addReg t (addr k) B (delta k)) τ pos = τ pos := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ m),
      Fin.foldl k (fun t (i : Fin k) =>
        addReg t (addr ⟨i.val, by omega⟩) B (delta ⟨i.val, by omega⟩)) τ pos = τ pos := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Fin.foldl_succ_last]
      dsimp only [Fin.val_last, addReg_eq, writeReg_eq]
      simp only [hout ⟨k, by omega⟩, ↓reduceIte]
      exact ih (by omega)
  exact hgen m le_rfl

private theorem ext_reg_bits {catLen : ℕ} {τ₁ τ₂ : Fin catLen → Bool}
    (h : ∀ i, τ₁ i = τ₂ i) : τ₁ = τ₂ := funext h

/-- Pointwise bit equality when two tapes agree on a `B`-bit block `[base, base + B)` because their
`readReg` values coincide. -/
private theorem eq_on_block_of_readReg_eq {catLen base B : ℕ} (hb : base + B ≤ catLen)
    {τ₁ τ₂ : Fin catLen → Bool} (h : readReg τ₁ base B = readReg τ₂ base B)
    (i : Fin catLen) (hi : base ≤ i.val ∧ i.val < base + B) : τ₁ i = τ₂ i := by
  have h1 := congrFun (writeReg_readReg τ₁ hb) i
  have h2 := congrFun (writeReg_readReg τ₂ hb) i
  dsimp only [writeReg_eq] at h1 h2
  simp only [hi, and_self, ↓reduceIte] at h1 h2
  rw [← h1, ← h2, h]

/-- **Core 8-step reversible group-shift identity**: executing the 8-step sequence for layer
`ℓ' + 1` equals `addLayerSpec C x (ℓ' + 1) sgn τ` on every single bit of the catalytic tape! -/
theorem addLayer_eight_step {n catLen : ℕ} (C : LayeredThresholdCircuit n) (x : Fin n → Bool)
    (hcat : tcCatLen C.depth C.width C.fanInBound ≤ catLen)
    (ℓ' : Fin C.depth) (sgn : Bool) (τ : Fin catLen → Bool) :
    let M := tcM C.fanInBound
    let τ1 := shiftTableStep C ℓ'.val 1 τ
    let τ2 := addLayerSpec C x ℓ'.val true τ1
    let τ3 := fanOutStep C ℓ' sgn τ2
    let τ4 := addLayerSpec C x ℓ'.val false τ3
    let τ5 := shiftTableStep C ℓ'.val (M - 1) τ4
    let τ6 := addLayerSpec C x ℓ'.val true τ5
    let τ7 := fanOutStep C ℓ' (!sgn) τ6
    let τ8 := addLayerSpec C x ℓ'.val false τ7
    τ8 = addLayerSpec C x (ℓ'.val + 1) sgn τ := by
  set B := tcB C.fanInBound
  set M := tcM C.fanInBound
  set W := C.width
  have hM : 0 < M := tcM_pos C.fanInBound
  have h2B : 2 ^ B = M := rfl
  have hFlt : ∀ r : Fin W, C.gateSum x ℓ' r < M := fun r =>
    lt_of_le_of_lt (C.gateSum_le_fanInBound x ℓ' r)
      (lt_trans (Nat.lt_succ_self _) (fanIn_add_one_lt_tcM C.fanInBound))
  have hsValid : ∀ (ℓ : Fin C.depth) (r : Fin W), sAddr W M B ℓ.val r.val + B ≤ catLen :=
    fun ℓ r => (sAddr_add_le ℓ.isLt r.isLt).trans hcat
  have htValid : ∀ (ℓ : Fin C.depth) (r : Fin W) (u : Fin M),
      tAddr W M B ℓ.val r.val u.val + B ≤ catLen :=
    fun ℓ r u => (tAddr_add_le ℓ.isLt r.isLt u.isLt).trans hcat
  have houtValid : 0 + B ≤ catLen := by
    have : B ≤ tcCatLen C.depth W C.fanInBound := by
      dsimp only [tcCatLen_eq]
      calc B = B * 1 := (Nat.mul_one B).symm
        _ ≤ B * (1 + C.depth * W * (M + 1)) := Nat.mul_le_mul_left _ (by omega)
    omega
  -- Helper: `addLayerSpec C x ℓ'.val s t` only modifies `S[ℓ', j]` (`j < W`).
  have hAddSpec : ∀ (s : Bool) (t : Fin catLen → Bool),
      (∀ r : Fin W, readReg (addLayerSpec C x ℓ'.val s t) (sAddr W M B ℓ'.val r.val) B =
        (readReg t (sAddr W M B ℓ'.val r.val) B + addDelta s M (C.gateSum x ℓ' r)) % M) ∧
      (∀ b, (∀ r : Fin W, sAddr W M B ℓ'.val r.val + B ≤ b ∨ b + B ≤ sAddr W M B ℓ'.val r.val) →
        readReg (addLayerSpec C x ℓ'.val s t) b B = readReg t b B) ∧
      (∀ pos : Fin catLen, (∀ r : Fin W, ¬ (sAddr W M B ℓ'.val r.val ≤ pos.val ∧
          pos.val < sAddr W M B ℓ'.val r.val + B)) →
        addLayerSpec C x ℓ'.val s t pos = t pos) := by
    intro s t
    dsimp only [addLayerSpec_eq]
    simp only [ℓ'.isLt, ↓reduceDIte]
    have hdisj : ∀ i j : Fin W, i ≠ j →
        sAddr W M B ℓ'.val i.val + B ≤ sAddr W M B ℓ'.val j.val ∨
        sAddr W M B ℓ'.val j.val + B ≤ sAddr W M B ℓ'.val i.val := fun i j hij =>
      block_disjoint fun heq => hij (Fin.ext (sAddr_inj i.isLt j.isLt heq).2)
    obtain ⟨he1, he2⟩ := foldl_addReg_eval (fun j : Fin W => sAddr W M B ℓ'.val j.val)
      (fun j => addDelta s M (C.gateSum x ℓ' j)) t (fun j => hsValid ℓ' j) hdisj
    exact ⟨fun r => by simpa [h2B] using he1 r, he2,
      fun pos hpos => foldl_addReg_bit _ _ t pos hpos⟩
  -- Helper: `shiftTableStep C ℓ'.val delta t` uses initial `s(r) = readReg t (sAddr ℓ' r) B`
  -- and only modifies `T[ℓ', r, (M - s(r)) % M]`.
  have hShiftSpec : ∀ (delta : ℕ) (t : Fin catLen → Bool),
      let s0 : Fin W → ℕ := fun r => readReg t (sAddr W M B ℓ'.val r.val) B
      (∀ r : Fin W, ∀ u : Fin M,
        readReg (shiftTableStep C ℓ'.val delta t) (tAddr W M B ℓ'.val r.val u.val) B =
          (readReg t (tAddr W M B ℓ'.val r.val u.val) B +
            if u.val = (M - s0 r) % M then delta else 0) % M) ∧
      (∀ b, (∀ r : Fin W, ∀ u : Fin M,
          tAddr W M B ℓ'.val r.val u.val + B ≤ b ∨ b + B ≤ tAddr W M B ℓ'.val r.val u.val) →
        readReg (shiftTableStep C ℓ'.val delta t) b B = readReg t b B) ∧
      (∀ pos : Fin catLen, (∀ r : Fin W, ∀ u : Fin M,
          ¬ (tAddr W M B ℓ'.val r.val u.val ≤ pos.val ∧
             pos.val < tAddr W M B ℓ'.val r.val u.val + B)) →
        shiftTableStep C ℓ'.val delta t pos = t pos) := by
    intro delta t
    dsimp only
    let s0 : Fin W → ℕ := fun r => readReg t (sAddr W M B ℓ'.val r.val) B
    let addrT : Fin W → ℕ := fun r => tAddr W M B ℓ'.val r.val ((M - s0 r) % M)
    have hEqFold : shiftTableStep C ℓ'.val delta t =
        Fin.foldl W (fun acc r => addReg acc (addrT r) B delta) t := by
      dsimp only [shiftTableStep_eq]
      have hgen : ∀ (k : ℕ) (hk : k ≤ W),
          Fin.foldl k (fun acc (r : Fin k) =>
            let s := readReg acc (sAddr W M B ℓ'.val r.val) B
            addReg acc (tAddr W M B ℓ'.val r.val ((M - s) % M)) B delta) t =
          Fin.foldl k (fun acc (r : Fin k) =>
            addReg acc (addrT ⟨r.val, by omega⟩) B delta) t ∧
          ∀ r' : Fin W, readReg (Fin.foldl k (fun acc (r : Fin k) =>
            addReg acc (addrT ⟨r.val, by omega⟩) B delta) t) (sAddr W M B ℓ'.val r'.val) B =
            s0 r' := by
        intro k hk
        induction k with
        | zero => exact ⟨rfl, fun _ => rfl⟩
        | succ k ih =>
          obtain ⟨hF, hS⟩ := ih (by omega)
          rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
          dsimp only [Fin.val_last, Fin.val_castSucc]
          rw [hF]
          have hSk : readReg _ (sAddr W M B ℓ'.val k) B = s0 ⟨k, by omega⟩ := hS ⟨k, by omega⟩
          refine ⟨by rw [hSk], fun r' => ?_⟩
          have hdisj : addrT ⟨k, by omega⟩ + B ≤ sAddr W M B ℓ'.val r'.val ∨
              sAddr W M B ℓ'.val r'.val + B ≤ addrT ⟨k, by omega⟩ :=
            (block_disjoint (sAddr_ne_tAddr (Nat.mod_lt _ hM))).symm
          rw [readReg_addReg_disjoint _ hdisj, hS r']
      exact (hgen W le_rfl).1
    rw [hEqFold]
    have hdisjT : ∀ i j : Fin W, i ≠ j → addrT i + B ≤ addrT j ∨ addrT j + B ≤ addrT i :=
      fun i j hij => block_disjoint fun heq =>
        hij (Fin.ext (tAddr_inj i.isLt j.isLt (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) heq).2.1)
    obtain ⟨he1, he2⟩ := foldl_addReg_eval addrT (fun _ => delta) t
      (fun r => htValid ℓ' r ⟨(M - s0 r) % M, Nat.mod_lt _ hM⟩) hdisjT
    refine ⟨fun r u => ?_, fun b hb => he2 b (fun r => hb r ⟨(M - s0 r) % M, Nat.mod_lt _ hM⟩),
      fun pos hpos => foldl_addReg_bit addrT (fun _ => delta) t pos
        (fun r => hpos r ⟨(M - s0 r) % M, Nat.mod_lt _ hM⟩)⟩
    by_cases hu : u.val = (M - s0 r) % M
    · have hu' : addrT r = tAddr W M B ℓ'.val r.val u.val := by simp [addrT, hu]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hu), ← hu']
      simpa [h2B] using he1 r
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hu), Nat.add_zero]
      have hdisjU : ∀ i : Fin W, addrT i + B ≤ tAddr W M B ℓ'.val r.val u.val ∨
          tAddr W M B ℓ'.val r.val u.val + B ≤ addrT i := fun i =>
        block_disjoint fun heq => by
          have hinj := tAddr_inj i.isLt r.isLt (Nat.mod_lt _ hM) u.isLt heq
          have hir : i = r := Fin.ext hinj.2.1
          subst hir; exact hu hinj.2.2.symm
      rw [he2 _ hdisjU, Nat.mod_eq_of_lt (by simpa [h2B] using readReg_lt t _ B)]
  have hAddDelta0 : ∀ s : Bool, addDelta s M 0 = 0 := fun s => by cases s <;> simp [addDelta_eq]
  have hModAdd : ∀ a b : ℕ, (a % M + b) % M = (a + b) % M := fun a b => by
    rw [Nat.add_mod (a % M), Nat.mod_mod, ← Nat.add_mod]
  -- Helper: `fanOutStep C ℓ' effSgn t` only modifies targets at layer `ℓ'.val + 1` (or `Out`).
  -- Express exact total delta added to each target register!
  have hFanSpec : ∀ (effSgn : Bool) (t : Fin catLen → Bool),
      let s0 : Fin W → ℕ := fun r => readReg t (sAddr W M B ℓ'.val r.val) B
      let gVal : Fin W → ℕ := fun r =>
        ∑ a : Fin M, if C.gateFn ℓ' r a.val then
          readReg t (tAddr W M B ℓ'.val r.val ((a.val + M - s0 r) % M)) B else 0
      (if hnext : ℓ'.val + 1 < C.depth then
        (∀ j : Fin W, readReg (fanOutStep C ℓ' effSgn t) (sAddr W M B (ℓ'.val + 1) j.val) B =
          (readReg t (sAddr W M B (ℓ'.val + 1) j.val) B +
            addDelta effSgn M (∑ r : Fin W, C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * gVal r)) % M) ∧
        (∀ pos : Fin catLen, (∀ j : Fin W, ¬ (sAddr W M B (ℓ'.val + 1) j.val ≤ pos.val ∧
            pos.val < sAddr W M B (ℓ'.val + 1) j.val + B)) →
          fanOutStep C ℓ' effSgn t pos = t pos)
      else
        readReg (fanOutStep C ℓ' effSgn t) 0 B =
          (readReg t 0 B + addDelta effSgn M (gVal C.outputGate)) % M ∧
        (∀ pos : Fin catLen, ¬ (0 ≤ pos.val ∧ pos.val < 0 + B) →
          fanOutStep C ℓ' effSgn t pos = t pos)) := by
    intro effSgn t
    dsimp only
    let s0 : Fin W → ℕ := fun r => readReg t (sAddr W M B ℓ'.val r.val) B
    let gVal : Fin W → ℕ := fun r =>
      ∑ a : Fin M, if C.gateFn ℓ' r a.val then
        readReg t (tAddr W M B ℓ'.val r.val ((a.val + M - s0 r) % M)) B else 0
    -- Target registers are disjoint from `S[ℓ', _]` and `T[ℓ', _, _]`.
    have hTgtDisjS : ∀ (r : Fin W),
        (if hnext : ℓ'.val + 1 < C.depth then
          ∀ j : Fin W, sAddr W M B (ℓ'.val + 1) j.val + B ≤ sAddr W M B ℓ'.val r.val ∨
            sAddr W M B ℓ'.val r.val + B ≤ sAddr W M B (ℓ'.val + 1) j.val
        else 0 + B ≤ sAddr W M B ℓ'.val r.val ∨ sAddr W M B ℓ'.val r.val + B ≤ 0) := fun r => by
      split_ifs with hnext
      · intro j; exact block_disjoint fun heq => by
          have := (sAddr_inj j.isLt r.isLt heq).1; omega
      · exact block_disjoint (sAddr_ne_zero W M ℓ'.val r.val)
    have hTgtDisjT : ∀ (r : Fin W) (u : Fin M),
        (if hnext : ℓ'.val + 1 < C.depth then
          ∀ j : Fin W, sAddr W M B (ℓ'.val + 1) j.val + B ≤ tAddr W M B ℓ'.val r.val u.val ∨
            tAddr W M B ℓ'.val r.val u.val + B ≤ sAddr W M B (ℓ'.val + 1) j.val
        else 0 + B ≤ tAddr W M B ℓ'.val r.val u.val ∨ tAddr W M B ℓ'.val r.val u.val + B ≤ 0) :=
      fun r u => by
        split_ifs with hnext
        · intro j; exact block_disjoint (sAddr_ne_tAddr u.isLt)
        · exact block_disjoint (tAddr_ne_zero W M ℓ'.val r.val u.val)
    -- Prove outer fold over `r < W` and inner fold over `a < M` accumulate exact sums!
    split_ifs with hnext
    · -- Case `ℓ' + 1 < d`: targets are `S[ℓ' + 1, j]`.
      have hTgtDisj : ∀ j₁ j₂ : Fin W, j₁ ≠ j₂ →
          sAddr W M B (ℓ'.val + 1) j₁.val + B ≤ sAddr W M B (ℓ'.val + 1) j₂.val ∨
          sAddr W M B (ℓ'.val + 1) j₂.val + B ≤ sAddr W M B (ℓ'.val + 1) j₁.val := fun j₁ j₂ hj =>
        block_disjoint fun heq => hj (Fin.ext (sAddr_inj j₁.isLt j₂.isLt heq).2)
      -- Inner step for fixed `r, a` preserves `S[ℓ', _]`, `T[ℓ', _, _]`, non-target bits,
      -- and adds `effSgn * w(ℓ'+1, j, r) * tv` into `S[ℓ'+1, j]`.
      have hInner : ∀ (r : Fin W) (t0 : Fin catLen → Bool),
          (∀ r' : Fin W, readReg t0 (sAddr W M B ℓ'.val r'.val) B = s0 r') →
          (∀ r' : Fin W, ∀ u : Fin M,
            readReg t0 (tAddr W M B ℓ'.val r'.val u.val) B =
              readReg t (tAddr W M B ℓ'.val r'.val u.val) B) →
          let res := Fin.foldl M (fun t' a =>
            if C.gateFn ℓ' r a.val then
              let tv := readReg t' (tAddr W M B ℓ'.val r.val ((a.val + M - s0 r) % M)) B
              Fin.foldl W (fun t'' j =>
                addReg t'' (sAddr W M B (ℓ'.val + 1) j.val) B
                  (addDelta effSgn M (C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * tv))) t'
            else t') t0
          (∀ r' : Fin W, readReg res (sAddr W M B ℓ'.val r'.val) B = s0 r') ∧
          (∀ r' : Fin W, ∀ u : Fin M,
            readReg res (tAddr W M B ℓ'.val r'.val u.val) B =
              readReg t (tAddr W M B ℓ'.val r'.val u.val) B) ∧
          (∀ j : Fin W, readReg res (sAddr W M B (ℓ'.val + 1) j.val) B =
            (readReg t0 (sAddr W M B (ℓ'.val + 1) j.val) B +
              addDelta effSgn M (C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * gVal r)) % M) ∧
          (∀ pos : Fin catLen, (∀ j : Fin W, ¬ (sAddr W M B (ℓ'.val + 1) j.val ≤ pos.val ∧
              pos.val < sAddr W M B (ℓ'.val + 1) j.val + B)) →
            res pos = t0 pos) := by
        intro r t0 hS0 hT0
        have hgen : ∀ k ≤ M,
            let res := Fin.foldl k (fun t' (a : Fin k) =>
              if C.gateFn ℓ' r a.val then
                let tv := readReg t' (tAddr W M B ℓ'.val r.val ((a.val + M - s0 r) % M)) B
                Fin.foldl W (fun t'' j =>
                  addReg t'' (sAddr W M B (ℓ'.val + 1) j.val) B
                    (addDelta effSgn M (C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * tv))) t'
              else t') t0
            (∀ r' : Fin W, readReg res (sAddr W M B ℓ'.val r'.val) B = s0 r') ∧
            (∀ r' : Fin W, ∀ u : Fin M,
              readReg res (tAddr W M B ℓ'.val r'.val u.val) B =
                readReg t (tAddr W M B ℓ'.val r'.val u.val) B) ∧
            (∀ j : Fin W, readReg res (sAddr W M B (ℓ'.val + 1) j.val) B =
              (readReg t0 (sAddr W M B (ℓ'.val + 1) j.val) B +
                addDelta effSgn M (C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r *
                  ∑ a : Fin k, if C.gateFn ℓ' r a.val then
                    readReg t (tAddr W M B ℓ'.val r.val ((a.val + M - s0 r) % M)) B else 0)) % M) ∧
            (∀ pos : Fin catLen, (∀ j : Fin W, ¬ (sAddr W M B (ℓ'.val + 1) j.val ≤ pos.val ∧
                pos.val < sAddr W M B (ℓ'.val + 1) j.val + B)) →
              res pos = t0 pos) := by
          intro k hk
          induction k with
          | zero =>
            refine ⟨hS0, hT0, fun j => ?_, fun _ _ => rfl⟩
            have hlt : readReg t0 (sAddr W M B (ℓ'.val + 1) j.val) B < M := by
              simpa [h2B] using readReg_lt t0 (sAddr W M B (ℓ'.val + 1) j.val) B
            simp [hAddDelta0, Nat.mod_eq_of_lt hlt]
          | succ k ih =>
            obtain ⟨iS, iT, iJ, iP⟩ := ih (by omega)
            set prev := Fin.foldl k (fun t' (a : Fin k) =>
              if C.gateFn ℓ' r a.val then
                let tv := readReg t' (tAddr W M B ℓ'.val r.val ((a.val + M - s0 r) % M)) B
                Fin.foldl W (fun t'' j =>
                  addReg t'' (sAddr W M B (ℓ'.val + 1) j.val) B
                    (addDelta effSgn M (C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * tv))) t'
              else t') t0
            have hstep_eq : Fin.foldl (k + 1) (fun t' (a : Fin (k + 1)) =>
                if C.gateFn ℓ' r a.val then
                  let tv := readReg t' (tAddr W M B ℓ'.val r.val ((a.val + M - s0 r) % M)) B
                  Fin.foldl W (fun t'' j =>
                    addReg t'' (sAddr W M B (ℓ'.val + 1) j.val) B
                      (addDelta effSgn M (C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * tv))) t'
                else t') t0 =
                if C.gateFn ℓ' r k then
                  let tv := readReg prev (tAddr W M B ℓ'.val r.val ((k + M - s0 r) % M)) B
                  Fin.foldl W (fun t'' j =>
                    addReg t'' (sAddr W M B (ℓ'.val + 1) j.val) B
                      (addDelta effSgn M (C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * tv))) prev
                else prev := by rw [Fin.foldl_succ_last]; rfl
            rw [hstep_eq]
            by_cases hg : C.gateFn ℓ' r k = true
            · simp only [hg, ↓reduceIte]
              have htv : readReg prev (tAddr W M B ℓ'.val r.val ((k + M - s0 r) % M)) B =
                  readReg t (tAddr W M B ℓ'.val r.val ((k + M - s0 r) % M)) B :=
                iT r ⟨(k + M - s0 r) % M, Nat.mod_lt _ hM⟩
              obtain ⟨he1, he2⟩ := foldl_addReg_eval
                (fun j : Fin W => sAddr W M B (ℓ'.val + 1) j.val)
                (fun j => addDelta effSgn M (C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r *
                  readReg prev (tAddr W M B ℓ'.val r.val ((k + M - s0 r) % M)) B))
                prev (fun j => hsValid ⟨ℓ'.val + 1, hnext⟩ j) hTgtDisj
              refine ⟨fun r' => ?_, fun r' u => ?_, fun j => ?_, fun pos hpos => ?_⟩
              · rw [he2 (sAddr W M B ℓ'.val r'.val) (by simpa [hnext] using hTgtDisjS r'), iS r']
              · rw [he2 (tAddr W M B ℓ'.val r'.val u.val) (by simpa [hnext] using hTgtDisjT r' u),
                  iT r' u]
              · have hej := he1 j
                rw [h2B] at hej
                rw [hej, iJ j, htv, Fin.sum_univ_castSucc]
                dsimp only [Fin.val_castSucc, Fin.val_last]
                simp only [hg, ↓reduceIte, Nat.mul_add]
                rw [hModAdd, Nat.add_assoc, Nat.add_mod, addDelta_mod effSgn hM, ← Nat.add_mod]
              · rw [foldl_addReg_bit _ _ prev pos hpos, iP pos hpos]
            · simp only [hg, Bool.false_eq_true, ↓reduceIte]
              refine ⟨iS, iT, fun j => ?_, iP⟩
              rw [iJ j, Fin.sum_univ_castSucc]
              dsimp only [Fin.val_castSucc, Fin.val_last]
              simp [hg]
        exact hgen M le_rfl
      -- Outer fold over `r < W`.
      have hOuter : ∀ (k : ℕ) (hk : k ≤ W),
          let res := Fin.foldl k (fun acc (r : Fin k) =>
            let s := readReg acc (sAddr W M B ℓ'.val r.val) B
            Fin.foldl M (fun t' a =>
              if C.gateFn ℓ' ⟨r.val, by omega⟩ a.val then
                let tv := readReg t' (tAddr W M B ℓ'.val r.val ((a.val + M - s) % M)) B
                Fin.foldl W (fun t'' j =>
                  addReg t'' (sAddr W M B (ℓ'.val + 1) j.val) B
                    (addDelta effSgn M
                      (C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j ⟨r.val, by omega⟩ * tv))) t'
              else t') acc) t
          (∀ r' : Fin W, readReg res (sAddr W M B ℓ'.val r'.val) B = s0 r') ∧
          (∀ r' : Fin W, ∀ u : Fin M,
            readReg res (tAddr W M B ℓ'.val r'.val u.val) B =
              readReg t (tAddr W M B ℓ'.val r'.val u.val) B) ∧
          (∀ j : Fin W, readReg res (sAddr W M B (ℓ'.val + 1) j.val) B =
            (readReg t (sAddr W M B (ℓ'.val + 1) j.val) B +
              addDelta effSgn M (∑ r : Fin k,
                C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j ⟨r.val, by omega⟩ *
                  gVal ⟨r.val, by omega⟩)) % M) ∧
          (∀ pos : Fin catLen, (∀ j : Fin W, ¬ (sAddr W M B (ℓ'.val + 1) j.val ≤ pos.val ∧
              pos.val < sAddr W M B (ℓ'.val + 1) j.val + B)) →
            res pos = t pos) := by
        intro k hk
        induction k with
        | zero =>
          refine ⟨fun _ => rfl, fun _ _ => rfl, fun j => ?_, fun _ _ => rfl⟩
          have hlt : readReg t (sAddr W M B (ℓ'.val + 1) j.val) B < M := by
            simpa [h2B] using readReg_lt t (sAddr W M B (ℓ'.val + 1) j.val) B
          simp [hAddDelta0, Nat.mod_eq_of_lt hlt]
        | succ k ih =>
          obtain ⟨iS, iT, iJ, iP⟩ := ih (by omega)
          rw [Fin.foldl_succ_last]
          dsimp only [Fin.val_last, Fin.val_castSucc]
          rw [iS ⟨k, by omega⟩]
          obtain ⟨nS, nT, nJ, nP⟩ := hInner ⟨k, by omega⟩ _ iS iT
          refine ⟨nS, nT, fun j => ?_, fun pos hpos => (nP pos hpos).trans (iP pos hpos)⟩
          rw [nJ j, iJ j, Fin.sum_univ_castSucc]
          dsimp only [Fin.val_castSucc, Fin.val_last]
          rw [hModAdd, Nat.add_assoc, Nat.add_mod, addDelta_mod effSgn hM, ← Nat.add_mod]
      obtain ⟨_, _, hJ, hP⟩ := hOuter W le_rfl
      have hEqFan : fanOutStep C ℓ' effSgn t =
          Fin.foldl W (fun acc (r : Fin W) =>
            let s := readReg acc (sAddr W M B ℓ'.val r.val) B
            Fin.foldl M (fun t' a =>
              if C.gateFn ℓ' r a.val then
                let tv := readReg t' (tAddr W M B ℓ'.val r.val ((a.val + M - s) % M)) B
                Fin.foldl W (fun t'' j =>
                  addReg t'' (sAddr W M B (ℓ'.val + 1) j.val) B
                    (addDelta effSgn M (C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * tv))) t'
              else t') acc) t := by
        dsimp only [fanOutStep_eq]; simp only [hnext, ↓reduceDIte]; rfl
      rw [hEqFan]
      exact ⟨hJ, hP⟩
    · -- Case `ℓ' + 1 = d`: target is `Out` (offset 0), active only for `r = C.outputGate`.
      have hInner : ∀ (r : Fin W) (t0 : Fin catLen → Bool),
          (∀ r' : Fin W, readReg t0 (sAddr W M B ℓ'.val r'.val) B = s0 r') →
          (∀ r' : Fin W, ∀ u : Fin M,
            readReg t0 (tAddr W M B ℓ'.val r'.val u.val) B =
              readReg t (tAddr W M B ℓ'.val r'.val u.val) B) →
          let res := Fin.foldl M (fun t' a =>
            if C.gateFn ℓ' r a.val then
              let tv := readReg t' (tAddr W M B ℓ'.val r.val ((a.val + M - s0 r) % M)) B
              if r = C.outputGate then addReg t' 0 B (addDelta effSgn M tv) else t'
            else t') t0
          (∀ r' : Fin W, readReg res (sAddr W M B ℓ'.val r'.val) B = s0 r') ∧
          (∀ r' : Fin W, ∀ u : Fin M,
            readReg res (tAddr W M B ℓ'.val r'.val u.val) B =
              readReg t (tAddr W M B ℓ'.val r'.val u.val) B) ∧
          readReg res 0 B =
            (readReg t0 0 B + addDelta effSgn M (if r = C.outputGate then gVal r else 0)) % M ∧
          (∀ pos : Fin catLen, ¬ (0 ≤ pos.val ∧ pos.val < 0 + B) → res pos = t0 pos) := by
        intro r t0 hS0 hT0
        have hgen : ∀ k ≤ M,
            let res := Fin.foldl k (fun t' (a : Fin k) =>
              if C.gateFn ℓ' r a.val then
                let tv := readReg t' (tAddr W M B ℓ'.val r.val ((a.val + M - s0 r) % M)) B
                if r = C.outputGate then addReg t' 0 B (addDelta effSgn M tv) else t'
              else t') t0
            (∀ r' : Fin W, readReg res (sAddr W M B ℓ'.val r'.val) B = s0 r') ∧
            (∀ r' : Fin W, ∀ u : Fin M,
              readReg res (tAddr W M B ℓ'.val r'.val u.val) B =
                readReg t (tAddr W M B ℓ'.val r'.val u.val) B) ∧
            readReg res 0 B =
              (readReg t0 0 B + addDelta effSgn M (if r = C.outputGate then
                ∑ a : Fin k, if C.gateFn ℓ' r a.val then
                  readReg t (tAddr W M B ℓ'.val r.val ((a.val + M - s0 r) % M)) B else 0
                else 0)) % M ∧
            (∀ pos : Fin catLen, ¬ (0 ≤ pos.val ∧ pos.val < 0 + B) → res pos = t0 pos) := by
          intro k hk
          induction k with
          | zero =>
            refine ⟨hS0, hT0, ?_, fun _ _ => rfl⟩
            have hlt : readReg t0 0 B < M := by simpa [h2B] using readReg_lt t0 0 B
            simp [hAddDelta0, Nat.mod_eq_of_lt hlt]
          | succ k ih =>
            obtain ⟨iS, iT, iO, iP⟩ := ih (by omega)
            set prev := Fin.foldl k (fun t' (a : Fin k) =>
              if C.gateFn ℓ' r a.val then
                let tv := readReg t' (tAddr W M B ℓ'.val r.val ((a.val + M - s0 r) % M)) B
                if r = C.outputGate then addReg t' 0 B (addDelta effSgn M tv) else t'
              else t') t0
            have hstep_eq : Fin.foldl (k + 1) (fun t' (a : Fin (k + 1)) =>
                if C.gateFn ℓ' r a.val then
                  let tv := readReg t' (tAddr W M B ℓ'.val r.val ((a.val + M - s0 r) % M)) B
                  if r = C.outputGate then addReg t' 0 B (addDelta effSgn M tv) else t'
                else t') t0 =
                if C.gateFn ℓ' r k then
                  let tv := readReg prev (tAddr W M B ℓ'.val r.val ((k + M - s0 r) % M)) B
                  if r = C.outputGate then addReg prev 0 B (addDelta effSgn M tv) else prev
                else prev := by rw [Fin.foldl_succ_last]; rfl
            rw [hstep_eq]
            by_cases hg : C.gateFn ℓ' r k = true
            · simp only [hg, ↓reduceIte]
              by_cases hro : r = C.outputGate
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hro)]
                have htv : readReg prev (tAddr W M B ℓ'.val r.val ((k + M - s0 r) % M)) B =
                    readReg t (tAddr W M B ℓ'.val r.val ((k + M - s0 r) % M)) B :=
                  iT r ⟨(k + M - s0 r) % M, Nat.mod_lt _ hM⟩
                refine ⟨fun r' => ?_, fun r' u => ?_, ?_, fun pos hpos => ?_⟩
                · rw [readReg_addReg_disjoint prev (by simpa [hnext] using hTgtDisjS r'), iS r']
                · rw [readReg_addReg_disjoint prev (by simpa [hnext] using hTgtDisjT r' u), iT r' u]
                · rw [readReg_addReg prev houtValid, h2B, htv, iO,
                    ite_eq_left_of_eq_true _ _ (eq_true hro),
                    ite_eq_left_of_eq_true _ _ (eq_true hro),
                    Fin.sum_univ_castSucc]
                  dsimp only [Fin.val_castSucc, Fin.val_last]
                  simp only [hg, ↓reduceIte]
                  rw [hModAdd, Nat.add_assoc, Nat.add_mod, addDelta_mod effSgn hM, ← Nat.add_mod]
                · dsimp only [addReg_eq, writeReg_eq]; simp only [hpos,
                  ↓reduceIte]; exact iP pos hpos
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hro)]
                exact ⟨iS, iT, by simpa [hro] using iO, iP⟩
            · simp only [hg, Bool.false_eq_true, ↓reduceIte]
              refine ⟨iS, iT, ?_, iP⟩
              rw [iO]
              by_cases hro : r = C.outputGate
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hro),
                  ite_eq_left_of_eq_true _ _ (eq_true hro), Fin.sum_univ_castSucc]; simp [hg]
              · simp [hro]
        exact hgen M le_rfl
      have hOuter : ∀ (k : ℕ) (hk : k ≤ W),
          let res := Fin.foldl k (fun acc (r : Fin k) =>
            let s := readReg acc (sAddr W M B ℓ'.val r.val) B
            Fin.foldl M (fun t' a =>
              if C.gateFn ℓ' ⟨r.val, by omega⟩ a.val then
                let tv := readReg t' (tAddr W M B ℓ'.val r.val ((a.val + M - s) % M)) B
                if (⟨r.val, by omega⟩ : Fin W) = C.outputGate then
                  addReg t' 0 B (addDelta effSgn M tv) else t'
              else t') acc) t
          (∀ r' : Fin W, readReg res (sAddr W M B ℓ'.val r'.val) B = s0 r') ∧
          (∀ r' : Fin W, ∀ u : Fin M,
            readReg res (tAddr W M B ℓ'.val r'.val u.val) B =
              readReg t (tAddr W M B ℓ'.val r'.val u.val) B) ∧
          readReg res 0 B =
            (readReg t 0 B + addDelta effSgn M (if C.outputGate.val < k then
              gVal C.outputGate else 0)) % M ∧
          (∀ pos : Fin catLen, ¬ (0 ≤ pos.val ∧ pos.val < 0 + B) → res pos = t pos) := by
        intro k hk
        induction k with
        | zero =>
          refine ⟨fun _ => rfl, fun _ _ => rfl, ?_, fun _ _ => rfl⟩
          have hlt : readReg t 0 B < M := by simpa [h2B] using readReg_lt t 0 B
          simp [hAddDelta0, Nat.mod_eq_of_lt hlt]
        | succ k ih =>
          obtain ⟨iS, iT, iO, iP⟩ := ih (by omega)
          rw [Fin.foldl_succ_last]
          dsimp only [Fin.val_last, Fin.val_castSucc]
          rw [iS ⟨k, by omega⟩]
          obtain ⟨nS, nT, nO, nP⟩ := hInner ⟨k, by omega⟩ _ iS iT
          refine ⟨nS, nT, ?_, fun pos hpos => (nP pos hpos).trans (iP pos hpos)⟩
          rw [nO, iO]
          by_cases hko : (⟨k, by omega⟩ : Fin W) = C.outputGate
          · have hval : C.outputGate.val = k := (congrArg Fin.val hko).symm
            simp only [hko, ↓reduceIte, show ¬ C.outputGate.val < k by omega,
              show C.outputGate.val < k + 1 by omega]
            rw [hAddDelta0, Nat.add_zero, hModAdd]
          · have hne : C.outputGate.val ≠ k := fun h => hko (Fin.ext h.symm)
            simp only [hko, ↓reduceIte, show (C.outputGate.val < k + 1 ↔
              C.outputGate.val < k) by omega]
            rw [hAddDelta0, Nat.add_zero, Nat.mod_mod]
      obtain ⟨_, _, hO, hP⟩ := hOuter W le_rfl
      have hEqFan : fanOutStep C ℓ' effSgn t =
          Fin.foldl W (fun acc (r : Fin W) =>
            let s := readReg acc (sAddr W M B ℓ'.val r.val) B
            Fin.foldl M (fun t' a =>
              if C.gateFn ℓ' r a.val then
                let tv := readReg t' (tAddr W M B ℓ'.val r.val ((a.val + M - s) % M)) B
                if r = C.outputGate then addReg t' 0 B (addDelta effSgn M tv) else t'
              else t') acc) t := by
        dsimp only [fanOutStep_eq]; simp only [hnext, ↓reduceDIte]; rfl
      rw [hEqFan]
      have hltW : C.outputGate.val < W := C.outputGate.isLt
      exact ⟨by simpa [hltW] using hO, hP⟩
  -- Now trace all 8 steps!
  dsimp only
  set τ1 := shiftTableStep C ℓ'.val 1 τ with hτ1_def
  set τ2 := addLayerSpec C x ℓ'.val true τ1 with hτ2_def
  set τ3 := fanOutStep C ℓ' sgn τ2 with hτ3_def
  set τ4 := addLayerSpec C x ℓ'.val false τ3 with hτ4_def
  set τ5 := shiftTableStep C ℓ'.val (M - 1) τ4 with hτ5_def
  set τ6 := addLayerSpec C x ℓ'.val true τ5 with hτ6_def
  set τ7 := fanOutStep C ℓ' (!sgn) τ6 with hτ7_def
  set τ8 := addLayerSpec C x ℓ'.val false τ7 with hτ8_def
  let s0 : Fin W → ℕ := fun r => readReg τ (sAddr W M B ℓ'.val r.val) B
  have hs0Lt : ∀ r, s0 r < M := fun r => by simpa [s0, h2B] using readReg_lt τ _ B
  -- Step 1 (`τ1`): `S[ℓ']` unchanged, `T[ℓ', r, u]` shifted by `+1` at `u = (M - s0 r) % M`.
  obtain ⟨h1T, h1Oth, h1Bit⟩ := hShiftSpec 1 τ
  rw [← hτ1_def] at h1T h1Oth h1Bit
  have h1S : ∀ r : Fin W, readReg τ1 (sAddr W M B ℓ'.val r.val) B = s0 r := fun r =>
    h1Oth (sAddr W M B ℓ'.val r.val) fun r' u => (block_disjoint (sAddr_ne_tAddr u.isLt)).symm
  -- Step 2 (`τ2`): `S[ℓ', r] = (s0 r + gateSum r) % M`, `T[ℓ']` unchanged.
  obtain ⟨h2S, h2Oth, h2Bit⟩ := hAddSpec true τ1
  rw [← hτ2_def] at h2S h2Oth h2Bit
  have h2S' : ∀ r : Fin W, readReg τ2 (sAddr W M B ℓ'.val r.val) B =
      (s0 r + C.gateSum x ℓ' r) % M := fun r => by
    rw [h2S r, h1S r]; simp [addDelta_eq, Nat.add_mod]
  have h2T : ∀ (r : Fin W) (u : Fin M),
      readReg τ2 (tAddr W M B ℓ'.val r.val u.val) B =
        (readReg τ (tAddr W M B ℓ'.val r.val u.val) B +
          if u.val = (M - s0 r) % M then 1 else 0) % M := fun r u => by
    rw [h2Oth (tAddr W M B ℓ'.val r.val u.val) (fun r' => block_disjoint (sAddr_ne_tAddr u.isLt)),
      h1T r u]
  -- Key index-matching equivalence: `(a + M - s2(r)) % M = (M - s0(r)) % M ↔ a = gateSum r`.
  have hIdxIff : ∀ (r : Fin W) (a : Fin M),
      (a.val + M - (s0 r + C.gateSum x ℓ' r) % M) % M = (M - s0 r) % M ↔
        a.val = C.gateSum x ℓ' r := by
    intro r a
    have ha := a.isLt
    have hs := hs0Lt r
    have hg := hFlt r
    constructor
    · intro heq
      have hlt := Nat.mod_lt (s0 r + C.gateSum x ℓ' r) hM
      have hL : (a.val + M - (s0 r + C.gateSum x ℓ' r) % M +
          (s0 r + C.gateSum x ℓ' r)) % M = a.val := by
        calc (a.val + M - (s0 r + C.gateSum x ℓ' r) % M + (s0 r + C.gateSum x ℓ' r)) % M
            = ((a.val + M - (s0 r + C.gateSum x ℓ' r) % M) % M +
                (s0 r + C.gateSum x ℓ' r) % M) % M := Nat.add_mod _ _ _
          _ = (a.val + M - (s0 r + C.gateSum x ℓ' r) % M +
                (s0 r + C.gateSum x ℓ' r) % M) % M := hModAdd _ _
          _ = (a.val + M) % M := by rw [Nat.sub_add_cancel (by omega)]
          _ = a.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      have hR : ((M - s0 r) % M + (s0 r + C.gateSum x ℓ' r) % M) % M = C.gateSum x ℓ' r := by
        calc ((M - s0 r) % M + (s0 r + C.gateSum x ℓ' r) % M) % M
            = (M - s0 r + (s0 r + C.gateSum x ℓ' r)) % M := (Nat.add_mod _ _ _).symm
          _ = (C.gateSum x ℓ' r + M) % M := by
              rw [show M - s0 r + (s0 r + C.gateSum x ℓ' r) = C.gateSum x ℓ' r + M by omega]
          _ = C.gateSum x ℓ' r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hg]
      rw [← hL, Nat.add_mod, heq, hR]
    · intro heq
      rw [heq]
      have hlt := Nat.mod_lt (s0 r + C.gateSum x ℓ' r) hM
      by_cases hsum : s0 r + C.gateSum x ℓ' r < M
      · rw [Nat.mod_eq_of_lt hsum]
        have : C.gateSum x ℓ' r + M - (s0 r + C.gateSum x ℓ' r) = M - s0 r := by omega
        rw [this]
      · have hmod : (s0 r + C.gateSum x ℓ' r) % M = s0 r + C.gateSum x ℓ' r - M := by
          have hsplit : s0 r + C.gateSum x ℓ' r = (s0 r + C.gateSum x ℓ' r - M) + M := by omega
          conv_lhs => rw [hsplit, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have : C.gateSum x ℓ' r + M - (s0 r + C.gateSum x ℓ' r - M) = (M - s0 r) + M := by omega
        rw [this, Nat.add_mod_right]
  -- Step 3 (`τ3`): targets gain `sgn * (garb + val)`.
  have hFan3 := hFanSpec sgn τ2
  rw [← hτ3_def] at hFan3
  -- Step 4 (`τ4`): `S[ℓ']` restored to `s0`!
  obtain ⟨h4S, h4Oth, h4Bit⟩ := hAddSpec false τ3
  rw [← hτ4_def] at h4S h4Oth h4Bit
  -- Step 5 (`τ5`): `T[ℓ']` restored to `τ`!
  obtain ⟨h5T, h5Oth, h5Bit⟩ := hShiftSpec (M - 1) τ4
  rw [← hτ5_def] at h5T h5Oth h5Bit
  -- Step 6 (`τ6`): `S[ℓ']` becomes `s2` again!
  obtain ⟨h6S, h6Oth, h6Bit⟩ := hAddSpec true τ5
  rw [← hτ6_def] at h6S h6Oth h6Bit
  -- Step 7 (`τ7`): targets gain `-sgn * garb`!
  have hFan7 := hFanSpec (!sgn) τ6
  rw [← hτ7_def] at hFan7
  -- Step 8 (`τ8`): `S[ℓ']` restored to `s0`!
  obtain ⟨h8S, h8Oth, h8Bit⟩ := hAddSpec false τ7
  rw [← hτ8_def] at h8S h8Oth h8Bit
  -- Prove `S[ℓ']` and `T[ℓ']` are untouched by `fanOutStep`, then check every bit!
  have h3S : ∀ r : Fin W, readReg τ3 (sAddr W M B ℓ'.val r.val) B =
      (s0 r + C.gateSum x ℓ' r) % M := fun r => by
    rw [← h2S' r]; dsimp only [readReg_eq]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · split_ifs at hFan3 with hnext
      · rw [hFan3.2 ⟨_, h⟩ fun j hj => by
          have hd := block_disjoint (B := B) (k₁ := 1 + ((ℓ'.val + 1) * W + j.val) * (M + 1))
            (k₂ := 1 + (ℓ'.val * W + r.val) * (M + 1)) fun heq => by
              have := (sAddr_inj j.isLt r.isLt heq).1; omega
          dsimp only [sAddr_eq] at hj ⊢; omega]
      · rw [hFan3.2 ⟨_, h⟩ fun hj => by
          have hd := block_disjoint (B := B) (k₁ := 0)
            (k₂ := 1 + (ℓ'.val * W + r.val) * (M + 1)) (sAddr_ne_zero W M ℓ'.val r.val)
          dsimp only [sAddr_eq] at hj ⊢; omega]
    · rfl
  have hCancelMod : ∀ a g : ℕ, ((a + g) % M + (M - g % M) % M) % M = a % M := fun a g => by
    have hlt := Nat.mod_lt g hM
    have h1 : (g + (M - g % M)) % M = 0 := by
      rw [Nat.add_mod, Nat.add_comm (g % M), hModAdd, Nat.add_comm, Nat.add_sub_of_le hlt.le,
        Nat.mod_self]
    rw [← Nat.add_mod, Nat.add_assoc, Nat.add_mod a, h1, Nat.add_zero, Nat.mod_mod]
  have h4S' : ∀ r : Fin W, readReg τ4 (sAddr W M B ℓ'.val r.val) B = s0 r := fun r => by
    rw [h4S r, h3S r]
    simp only [addDelta_eq, Bool.false_eq_true, ↓reduceIte]
    exact (hCancelMod (s0 r) (C.gateSum x ℓ' r)).trans (Nat.mod_eq_of_lt (hs0Lt r))
  have h3T : ∀ (r : Fin W) (u : Fin M),
      readReg τ3 (tAddr W M B ℓ'.val r.val u.val) B =
        readReg τ2 (tAddr W M B ℓ'.val r.val u.val) B := fun r u => by
    dsimp only [readReg_eq]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · split_ifs at hFan3 with hnext
      · rw [hFan3.2 ⟨_, h⟩ fun j hj => by
          have hd := block_disjoint (B := B) (k₁ := 1 + ((ℓ'.val + 1) * W + j.val) * (M + 1))
            (k₂ := 1 + (ℓ'.val * W + r.val) * (M + 1) + 1 + u.val) (sAddr_ne_tAddr u.isLt)
          dsimp only [sAddr_eq, tAddr_eq] at hj ⊢; omega]
      · rw [hFan3.2 ⟨_, h⟩ fun hj => by
          have hd := block_disjoint (B := B) (k₁ := 0)
            (k₂ := 1 + (ℓ'.val * W + r.val) * (M + 1) + 1 + u.val)
            (tAddr_ne_zero W M ℓ'.val r.val u.val)
          dsimp only [tAddr_eq] at hj ⊢; omega]
    · rfl
  have h5T' : ∀ (r : Fin W) (u : Fin M),
      readReg τ5 (tAddr W M B ℓ'.val r.val u.val) B =
        readReg τ (tAddr W M B ℓ'.val r.val u.val) B := fun r u => by
    have h4T : readReg τ4 (tAddr W M B ℓ'.val r.val u.val) B =
        readReg τ2 (tAddr W M B ℓ'.val r.val u.val) B := by
      rw [h4Oth (tAddr W M B ℓ'.val r.val u.val) (fun r' => block_disjoint (sAddr_ne_tAddr u.isLt)),
        h3T r u]
    rw [h5T r u]; dsimp only; simp only [h4S' r, h4T, h2T r u]
    split_ifs with hu
    · rw [hModAdd, Nat.add_assoc, show 1 + (M - 1) = M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by simpa [h2B] using readReg_lt τ _ B)]
    · rw [Nat.add_zero, Nat.add_zero, Nat.mod_mod,
        Nat.mod_eq_of_lt (by simpa [h2B] using readReg_lt τ _ B)]
  have h5S : ∀ r : Fin W, readReg τ5 (sAddr W M B ℓ'.val r.val) B = s0 r := fun r => by
    rw [h5Oth (sAddr W M B ℓ'.val r.val)
      (fun r' u => (block_disjoint (sAddr_ne_tAddr u.isLt)).symm), h4S' r]
  have h6S' : ∀ r : Fin W, readReg τ6 (sAddr W M B ℓ'.val r.val) B =
      (s0 r + C.gateSum x ℓ' r) % M := fun r => by
    rw [h6S r, h5S r]; simp [addDelta_eq, Nat.add_mod]
  have h6T : ∀ (r : Fin W) (u : Fin M),
      readReg τ6 (tAddr W M B ℓ'.val r.val u.val) B =
        readReg τ (tAddr W M B ℓ'.val r.val u.val) B := fun r u => by
    rw [h6Oth (tAddr W M B ℓ'.val r.val u.val) (fun r' => block_disjoint (sAddr_ne_tAddr u.isLt)),
      h5T' r u]
  have h7S : ∀ r : Fin W, readReg τ7 (sAddr W M B ℓ'.val r.val) B =
      (s0 r + C.gateSum x ℓ' r) % M := fun r => by
    rw [← h6S' r]; dsimp only [readReg_eq]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · split_ifs at hFan7 with hnext
      · rw [hFan7.2 ⟨_, h⟩ fun j hj => by
          have hd := block_disjoint (B := B) (k₁ := 1 + ((ℓ'.val + 1) * W + j.val) * (M + 1))
            (k₂ := 1 + (ℓ'.val * W + r.val) * (M + 1)) fun heq => by
              have := (sAddr_inj j.isLt r.isLt heq).1; omega
          dsimp only [sAddr_eq] at hj ⊢; omega]
      · rw [hFan7.2 ⟨_, h⟩ fun hj => by
          have hd := block_disjoint (B := B) (k₁ := 0)
            (k₂ := 1 + (ℓ'.val * W + r.val) * (M + 1)) (sAddr_ne_zero W M ℓ'.val r.val)
          dsimp only [sAddr_eq] at hj ⊢; omega]
    · rfl
  have h8S' : ∀ r : Fin W, readReg τ8 (sAddr W M B ℓ'.val r.val) B = s0 r := fun r => by
    rw [h8S r, h7S r]
    simp only [addDelta_eq, Bool.false_eq_true, ↓reduceIte]
    exact (hCancelMod (s0 r) (C.gateSum x ℓ' r)).trans (Nat.mod_eq_of_lt (hs0Lt r))
  have h8T' : ∀ (r : Fin W) (u : Fin M),
      readReg τ8 (tAddr W M B ℓ'.val r.val u.val) B =
        readReg τ (tAddr W M B ℓ'.val r.val u.val) B := fun r u => by
    rw [h8Oth (tAddr W M B ℓ'.val r.val u.val) (fun r' => block_disjoint (sAddr_ne_tAddr u.isLt))]
    rw [← h6T r u]; dsimp only [readReg_eq]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · split_ifs at hFan7 with hnext
      · rw [hFan7.2 ⟨_, h⟩ fun j hj => by
          have hd := block_disjoint (B := B) (k₁ := 1 + ((ℓ'.val + 1) * W + j.val) * (M + 1))
            (k₂ := 1 + (ℓ'.val * W + r.val) * (M + 1) + 1 + u.val) (sAddr_ne_tAddr u.isLt)
          dsimp only [sAddr_eq, tAddr_eq] at hj ⊢; omega]
      · rw [hFan7.2 ⟨_, h⟩ fun hj => by
          have hd := block_disjoint (B := B) (k₁ := 0)
            (k₂ := 1 + (ℓ'.val * W + r.val) * (M + 1) + 1 + u.val)
            (tAddr_ne_zero W M ℓ'.val r.val u.val)
          dsimp only [tAddr_eq] at hj ⊢; omega]
    · rfl
  -- Key mod-`M` cancellation between `gVal2 r` (Step 3) and `gVal6 r` (Step 7):
  -- `gVal2 r ≡ gVal6 r + (C.layerVal x (ℓ'.val + 1) r).toNat [MOD M]`!
  let gVal2 : Fin W → ℕ := fun r =>
    ∑ a : Fin M, if C.gateFn ℓ' r a.val then
      readReg τ2 (tAddr W M B ℓ'.val r.val ((a.val +
        M - readReg τ2 (sAddr W M B ℓ'.val r.val) B) % M)) B
    else 0
  let gVal6 : Fin W → ℕ := fun r =>
    ∑ a : Fin M, if C.gateFn ℓ' r a.val then
      readReg τ6 (tAddr W M B ℓ'.val r.val ((a.val +
        M - readReg τ6 (sAddr W M B ℓ'.val r.val) B) % M)) B
    else 0
  have hDiff : ∀ r : Fin W, gVal2 r % M = (gVal6 r + (C.layerVal x (ℓ'.val + 1) r).toNat) % M := by
    intro r
    have hsum_mod : ∀ (f g : Fin M → ℕ), (∀ a, f a % M = g a % M) →
        (∑ a : Fin M, f a) % M = (∑ a : Fin M, g a) % M := by
      intro f g hfg
      have : ∀ s : Finset (Fin M), (∑ a ∈ s, f a) % M = (∑ a ∈ s, g a) % M := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, hfg a, ih, ← Nat.add_mod]
      exact this Finset.univ
    have hterm : ∀ a : Fin M,
        (if C.gateFn ℓ' r a.val then
          readReg τ2 (tAddr W M B ℓ'.val r.val
            ((a.val + M - readReg τ2 (sAddr W M B ℓ'.val r.val) B) % M)) B
        else 0) % M =
        ((if C.gateFn ℓ' r a.val then
          readReg τ6 (tAddr W M B ℓ'.val r.val
            ((a.val + M - readReg τ6 (sAddr W M B ℓ'.val r.val) B) % M)) B
        else 0) +
          if a.val = C.gateSum x ℓ' r then (C.gateFn ℓ' r a.val).toNat else 0) % M := by
      intro a
      rw [h2S' r, h6S' r]
      set u : Fin M := ⟨(a.val + M - (s0 r + C.gateSum x ℓ' r) % M) % M, Nat.mod_lt _ hM⟩
      rw [h2T r u, h6T r u]
      have hiff := hIdxIff r a
      change u.val = (M - s0 r) % M ↔ a.val = C.gateSum x ℓ' r at hiff
      cases hgf : C.gateFn ℓ' r a.val
      · simp
      · simp only [↓reduceIte, Bool.toNat_true]
        by_cases ha : a.val = C.gateSum x ℓ' r
        · simp [ha, hiff.mpr ha]
        · simp [ha, mt hiff.mp ha]
    have hcomb := hsum_mod _ _ hterm
    have hsum_add : (∑ a : Fin M,
        ((if C.gateFn ℓ' r a.val then
            readReg τ6 (tAddr W M B ℓ'.val r.val
              ((a.val + M - readReg τ6 (sAddr W M B ℓ'.val r.val) B) % M)) B
          else 0) +
          if a.val = C.gateSum x ℓ' r then (C.gateFn ℓ' r a.val).toNat else 0)) =
        gVal6 r + (C.layerVal x (ℓ'.val + 1) r).toNat := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [C.layerVal_succ_eq_gateFn x ℓ' r]
      have : (∑ a : Fin M, if a.val = C.gateSum x ℓ' r then (C.gateFn ℓ' r a.val).toNat else 0) =
          (C.gateFn ℓ' r (C.gateSum x ℓ' r)).toNat := by
        rw [Finset.sum_eq_single ⟨C.gateSum x ℓ' r, hFlt r⟩]
        · simp
        · intro a _ hne
          have : a.val ≠ C.gateSum x ℓ' r := fun h => hne (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact this
    exact hcomb.trans (by rw [hsum_add])
  -- Finally, check equality on every bit `pos : Fin catLen`!
  funext pos
  -- Case 1: `pos` is inside `S[ℓ', r]` for some `r : Fin W`.
  by_cases hInS : ∃ r : Fin W, sAddr W M B ℓ'.val r.val ≤ pos.val ∧
      pos.val < sAddr W M B ℓ'.val r.val + B
  · obtain ⟨r, hr⟩ := hInS
    have hτ8 : τ8 pos = τ pos :=
      eq_on_block_of_readReg_eq (hsValid ℓ' r) (h8S' r) pos hr
    rw [hτ8]
    dsimp only [addLayerSpec_eq]
    split_ifs with hnext
    · exact (foldl_addReg_bit _ _ τ pos fun j hj => by
        have hd := block_disjoint (B := B) (k₁ := 1 + ((ℓ'.val + 1) * W + j.val) * (M + 1))
          (k₂ := 1 + (ℓ'.val * W + r.val) * (M + 1)) fun heq => by
            have := (sAddr_inj j.isLt r.isLt heq).1; omega
        dsimp only [sAddr_eq, B, M, W] at hj hr hd; omega).symm
    · dsimp only [addReg_eq, writeReg_eq]
      have hd := block_disjoint (B := B) (k₁ := 0)
        (k₂ := 1 + (ℓ'.val * W + r.val) * (M + 1)) (sAddr_ne_zero W M ℓ'.val r.val)
      dsimp only [sAddr_eq, B, M, W] at hr hd ⊢
      simp only [show ¬ (0 ≤ pos.val ∧ pos.val < 0 + tcB C.fanInBound) by omega, ↓reduceIte]
  -- Case 2: `pos` is inside `T[ℓ', r, u]` for some `r : Fin W, u : Fin M`.
  by_cases hInT : ∃ (r : Fin W) (u : Fin M), tAddr W M B ℓ'.val r.val u.val ≤ pos.val ∧
      pos.val < tAddr W M B ℓ'.val r.val u.val + B
  · obtain ⟨r, u, hru⟩ := hInT
    have hτ8 : τ8 pos = τ pos :=
      eq_on_block_of_readReg_eq (htValid ℓ' r u) (h8T' r u) pos hru
    rw [hτ8]
    dsimp only [addLayerSpec_eq]
    split_ifs with hnext
    · exact (foldl_addReg_bit _ _ τ pos fun j hj => by
        have hd := block_disjoint (B := B) (k₁ := 1 + ((ℓ'.val + 1) * W + j.val) * (M + 1))
          (k₂ := 1 + (ℓ'.val * W + r.val) * (M + 1) + 1 + u.val) (sAddr_ne_tAddr u.isLt)
        dsimp only [sAddr_eq, tAddr_eq, B, M, W] at hj hru hd; omega).symm
    · dsimp only [addReg_eq, writeReg_eq]
      have hd := block_disjoint (B := B) (k₁ := 0)
        (k₂ := 1 + (ℓ'.val * W + r.val) * (M + 1) + 1 + u.val)
        (tAddr_ne_zero W M ℓ'.val r.val u.val)
      dsimp only [tAddr_eq, B, M, W] at hru hd ⊢
      simp only [show ¬ (0 ≤ pos.val ∧ pos.val < 0 + tcB C.fanInBound) by omega, ↓reduceIte]
  -- Case 3: `pos` is in neither `S[ℓ']` nor `T[ℓ']`.
  push Not at hInS hInT
  by_cases hnext : ℓ'.val + 1 < C.depth
  · simp only [hnext, ↓reduceDIte] at hFan3 hFan7
    by_cases hInTgt : ∃ j : Fin W, sAddr W M B (ℓ'.val + 1) j.val ≤ pos.val ∧
        pos.val < sAddr W M B (ℓ'.val + 1) j.val + B
    · obtain ⟨j, hj⟩ := hInTgt
      -- Compare `readReg` at `S[ℓ'+1, j]` between `τ8` and `addLayerSpec C x (ℓ'+1) sgn τ`!
      have hTgtEq : readReg τ8 (sAddr W M B (ℓ'.val + 1) j.val) B =
          readReg (addLayerSpec C x (ℓ'.val + 1) sgn τ) (sAddr W M B (ℓ'.val + 1) j.val) B := by
        have hDisjS' : ∀ r : Fin W,
            sAddr W M B ℓ'.val r.val + B ≤ sAddr W M B (ℓ'.val + 1) j.val ∨
            sAddr W M B (ℓ'.val + 1) j.val + B ≤ sAddr W M B ℓ'.val r.val := fun r =>
          block_disjoint fun heq => by have := (sAddr_inj r.isLt j.isLt heq).1; omega
        have hDisjT' : ∀ (r : Fin W) (u : Fin M),
            tAddr W M B ℓ'.val r.val u.val + B ≤ sAddr W M B (ℓ'.val + 1) j.val ∨
            sAddr W M B (ℓ'.val + 1) j.val + B ≤ tAddr W M B ℓ'.val r.val u.val := fun r u =>
          (block_disjoint (sAddr_ne_tAddr u.isLt)).symm
        rw [h8Oth _ hDisjS', hFan7.1 j, h6Oth _ hDisjS', h5Oth _ hDisjT', h4Oth _ hDisjS',
          hFan3.1 j, h2Oth _ hDisjS', h1Oth _ hDisjT']
        -- LHS is `(τ_j + addDelta sgn M (∑ w * gVal2) + addDelta (!sgn) M (∑ w * gVal6)) % M`.
        -- Show `∑ w * gVal2 ≡ ∑ w * gVal6 + gateSum (ℓ'+1) j [MOD M]`.
        have hSumMod : (∑ r : Fin W, C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * gVal2 r) % M =
            ((∑ r : Fin W, C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * gVal6 r) +
              C.gateSum x ⟨ℓ'.val + 1, hnext⟩ j) % M := by
          dsimp only [LayeredThresholdCircuit.gateSum_eq]
          rw [← Finset.sum_add_distrib]
          have : ∀ s : Finset (Fin W),
              (∑ r ∈ s, C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * gVal2 r) % M =
              (∑ r ∈ s, (C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * gVal6 r +
                C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * (C.layerVal x (ℓ'.val +
                  1) r).toNat)) % M := by
            intro s
            classical
            induction s using Finset.induction_on with
            | empty => simp
            | insert r s hr ih =>
              rw [Finset.sum_insert hr, Finset.sum_insert hr, Nat.add_mod, ih]
              have hrMod : (C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * gVal2 r) % M =
                  (C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * gVal6 r +
                    C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r *
                      (C.layerVal x (ℓ'.val + 1) r).toNat) % M := by
                rw [Nat.mul_mod, hDiff r, ← Nat.mul_mod, Nat.mul_add]
              rw [hrMod, ← Nat.add_mod]
          exact this Finset.univ
        have hD1 : addDelta sgn M (∑ r : Fin W, C.wireWeight ⟨ℓ'.val +
          1, hnext⟩ j r * gVal2 r) % M =
            addDelta sgn M ((∑ r : Fin W, C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * gVal6 r) +
              C.gateSum x ⟨ℓ'.val + 1, hnext⟩ j) % M := by
          cases sgn <;> simp [addDelta_eq, hSumMod]
        have hcancel : (addDelta sgn M (∑ r : Fin W, C.wireWeight ⟨ℓ'.val +
          1, hnext⟩ j r * gVal2 r) +
            addDelta (!sgn) M (∑ r : Fin W, C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * gVal6 r)) % M =
            addDelta sgn M (C.gateSum x ⟨ℓ'.val + 1, hnext⟩ j) % M := by
          rw [Nat.add_mod, hD1, ← addDelta_mod sgn hM, ← Nat.add_mod,
            Nat.add_right_comm, Nat.add_mod, addDelta_add_cancel sgn hM, Nat.zero_add, Nat.mod_mod]
        have hLHS : ((readReg τ (sAddr W M B (ℓ'.val + 1) j.val) B +
              addDelta sgn M (∑ r : Fin W, C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * gVal2 r)) % M +
              addDelta (!sgn) M (∑ r : Fin W, C.wireWeight ⟨ℓ'.val + 1, hnext⟩ j r * gVal6 r)) % M =
            (readReg τ (sAddr W M B (ℓ'.val + 1) j.val) B +
              addDelta sgn M (C.gateSum x ⟨ℓ'.val + 1, hnext⟩ j)) % M := by
          rw [hModAdd, Nat.add_assoc, Nat.add_mod, hcancel, ← Nat.add_mod]
        -- RHS `addLayerSpec C x (ℓ'+1) sgn τ` at `S[ℓ'+1, j]`:
        dsimp only [addLayerSpec_eq]
        simp only [hnext, ↓reduceDIte]
        have hdisj : ∀ j₁ j₂ : Fin W, j₁ ≠ j₂ →
            sAddr W M B (ℓ'.val + 1) j₁.val + B ≤ sAddr W M B (ℓ'.val + 1) j₂.val ∨
            sAddr W M B (ℓ'.val + 1) j₂.val + B ≤ sAddr W M B (ℓ'.val + 1) j₁.val :=
          fun j₁ j₂ hne => block_disjoint fun heq => hne (Fin.ext (sAddr_inj j₁.isLt j₂.isLt heq).2)
        have hRHS := (foldl_addReg_eval (fun j' : Fin W => sAddr W M B (ℓ'.val + 1) j'.val)
          (fun j' => addDelta sgn M (C.gateSum x ⟨ℓ'.val + 1, hnext⟩ j')) τ
          (fun j' => hsValid ⟨ℓ'.val + 1, hnext⟩ j') hdisj).1 j
        rw [h2B] at hRHS
        exact hLHS.trans hRHS.symm
      exact eq_on_block_of_readReg_eq (hsValid ⟨ℓ'.val + 1, hnext⟩ j) hTgtEq pos hj
    · push Not at hInTgt
      have hτ8 : τ8 pos = τ pos := by
        rw [h8Bit pos (fun r h => by exact absurd h.2 (not_lt.mpr (hInS r h.1))),
          hFan7.2 pos (fun j h => by exact absurd h.2 (not_lt.mpr (hInTgt j h.1))),
          h6Bit pos (fun r h => by exact absurd h.2 (not_lt.mpr (hInS r h.1))),
          h5Bit pos (fun r u h => by exact absurd h.2 (not_lt.mpr (hInT r u h.1))),
          h4Bit pos (fun r h => by exact absurd h.2 (not_lt.mpr (hInS r h.1))),
          hFan3.2 pos (fun j h => by exact absurd h.2 (not_lt.mpr (hInTgt j h.1))),
          h2Bit pos (fun r h => by exact absurd h.2 (not_lt.mpr (hInS r h.1))),
          h1Bit pos (fun r u h => by exact absurd h.2 (not_lt.mpr (hInT r u h.1)))]
      rw [hτ8]
      dsimp only [addLayerSpec_eq]
      simp only [hnext, ↓reduceDIte]
      exact (foldl_addReg_bit _ _ τ pos
        (fun j h => absurd h.2 (not_lt.mpr (hInTgt j h.1)))).symm
  · -- Case `ℓ' + 1 = d` (`¬ (ℓ' + 1 < d)`): target is `Out` (`[0, B)`).
    have hEqD : ℓ'.val + 1 = C.depth := by have := ℓ'.isLt; omega
    simp only [hnext, ↓reduceDIte] at hFan3 hFan7
    by_cases hInOut : 0 ≤ pos.val ∧ pos.val < 0 + B
    · have hOutEq : readReg τ8 0 B = readReg (addLayerSpec C x (ℓ'.val + 1) sgn τ) 0 B := by
        have hDisjS' : ∀ r : Fin W,
            sAddr W M B ℓ'.val r.val + B ≤ 0 ∨ 0 + B ≤ sAddr W M B ℓ'.val r.val := fun r =>
          (block_disjoint (sAddr_ne_zero W M ℓ'.val r.val)).symm
        have hDisjT' : ∀ (r : Fin W) (u : Fin M),
            tAddr W M B ℓ'.val r.val u.val + B ≤ 0 ∨ 0 + B ≤ tAddr W M B ℓ'.val r.val u.val :=
          fun r u => (block_disjoint (tAddr_ne_zero W M ℓ'.val r.val u.val)).symm
        rw [h8Oth _ hDisjS', hFan7.1, h6Oth _ hDisjS', h5Oth _ hDisjT', h4Oth _ hDisjS',
          hFan3.1, h2Oth _ hDisjS', h1Oth _ hDisjT']
        have hDiffO := hDiff C.outputGate
        rw [hEqD] at hDiffO
        have hD1 : addDelta sgn M (gVal2 C.outputGate) % M =
            addDelta sgn M (gVal6 C.outputGate + (C.eval x).toNat) % M := by
          cases sgn <;> simp [addDelta_eq, hDiffO, LayeredThresholdCircuit.eval_eq]
        have hcancel : (addDelta sgn M (gVal2 C.outputGate) +
            addDelta (!sgn) M (gVal6 C.outputGate)) % M =
            addDelta sgn M (C.eval x).toNat % M := by
          rw [Nat.add_mod, hD1, ← addDelta_mod sgn hM, ← Nat.add_mod,
            Nat.add_right_comm, Nat.add_mod, addDelta_add_cancel sgn hM, Nat.zero_add, Nat.mod_mod]
        dsimp only [addLayerSpec_eq]
        simp only [hnext, ↓reduceDIte]
        rw [readReg_addReg τ houtValid, h2B, hModAdd, Nat.add_assoc, Nat.add_mod,
          hcancel, ← Nat.add_mod]
      exact eq_on_block_of_readReg_eq houtValid hOutEq pos hInOut
    · have hτ8 : τ8 pos = τ pos := by
        rw [h8Bit pos (fun r h => absurd h.2 (not_lt.mpr (hInS r h.1))),
          hFan7.2 pos hInOut,
          h6Bit pos (fun r h => absurd h.2 (not_lt.mpr (hInS r h.1))),
          h5Bit pos (fun r u h => absurd h.2 (not_lt.mpr (hInT r u h.1))),
          h4Bit pos (fun r h => absurd h.2 (not_lt.mpr (hInS r h.1))),
          hFan3.2 pos hInOut,
          h2Bit pos (fun r h => absurd h.2 (not_lt.mpr (hInS r h.1))),
          h1Bit pos (fun r u h => absurd h.2 (not_lt.mpr (hInT r u h.1)))]
      rw [hτ8]
      dsimp only [addLayerSpec_eq]
      simp only [hnext, ↓reduceDIte]
      dsimp only [addReg_eq, writeReg_eq]
      have hgeB : tcB C.fanInBound ≤ pos.val := by dsimp only [B] at hInOut; omega
      simp [hgeB]

end GroupShiftIdentity

end Papers.arxiv_2512_09374
