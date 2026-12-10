import Mathlib

open scoped BigOperators

def MichelPrescribedSigns.isSign (x : ℝ) : Prop := x = 1 ∨ x = -1

def MichelPrescribedSigns.allowedArc {n : ℕ} (T : Finset (Fin (n + 1)))
    (src dst : Fin (n + 1)) : Prop :=
  src.val + 1 = dst.val ∨ (dst = 0 ∧ (src = Fin.last n ∨ src ∈ T))

def MichelPrescribedSigns.signedSupport {n : ℕ} (T : Finset (Fin (n + 1)))
    (shift ret : Fin (n + 1) → ℝ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  (∀ dst src, A dst src ≠ 0 ↔ MichelPrescribedSigns.allowedArc T src dst) ∧
    (∀ dst src, src.val + 1 = dst.val → 0 < shift src * A dst src) ∧
    (∀ src, MichelPrescribedSigns.allowedArc T src 0 → 0 < ret src * A 0 src)

noncomputable def MichelPrescribedSigns.cycleSign {n : ℕ}
    (shift ret : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  ret j * ∏ k : Fin (n + 1), if k < j then shift k else 1

def MichelPrescribedSigns.realizes {n : ℕ} (T : Finset (Fin (n + 1)))
    (shift ret : Fin (n + 1) → ℝ) (θ r : ℝ) : Prop :=
  ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
    MichelPrescribedSigns.signedSupport T shift ret A ∧
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ spectrum ℂ (A.map (fun x => (x : ℂ)))

def MichelPrescribedSigns.scalarTest {ι : Type*} (s c : ℝ) (b a : ι → ℝ) : Prop :=
  ((s ≠ 0 → ∃ j, 0 < b j * s) ∧
    (s = 0 → (∀ j, b j = 0) ∨ (∃ j k, 0 < b j ∧ b k < 0))) ∧
  ((s = 0 ∧ 0 < c) ∨
    (∃ j, 0 < b j * s ∧ 0 < b j * (c * b j - a j * s)) ∨
    (∃ j, b j = 0 ∧ a j < 0) ∨
    (∃ j k, 0 < b j ∧ b k < 0 ∧ -a j * b k + a k * b j < 0))

def MichelPrescribedSigns.angleTest {n : ℕ} (T : Finset (Fin (n + 1)))
    (shift ret : Fin (n + 1) → ℝ) (θ : ℝ) : Prop :=
  let σ := MichelPrescribedSigns.cycleSign shift ret
  let s := Real.sin (((n + 1 : ℕ) : ℝ) * θ)
  let c := σ (Fin.last n) * Real.cos (((n + 1 : ℕ) : ℝ) * θ)
  let b : T → ℝ := fun j => σ j * Real.sin (((n - j.val.val : ℕ) : ℝ) * θ)
  let a : T → ℝ := fun j => σ (Fin.last n) * σ j * Real.cos (((n - j.val.val : ℕ) : ℝ) * θ)
  MichelPrescribedSigns.scalarTest s c b a

def MichelPrescribedSigns.angleGrid (N : ℕ) : Set ℝ :=
  {θ | ∃ d : ℕ, 0 < d ∧ d ≤ N ∧
    ∃ k : ℕ, k ≤ d ∧ θ = (k : ℝ) * Real.pi / (d : ℝ)}

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ T : Finset (Fin (n + 1)), Fin.last n ∉ T →
    ∀ shift ret : Fin (n + 1) → ℝ,
      (∀ k, MichelPrescribedSigns.isSign (shift k)) →
      (∀ k, MichelPrescribedSigns.isSign (ret k)) →
      (∀ θ r : ℝ, 0 < θ → θ < Real.pi → 0 < r →
        (MichelPrescribedSigns.realizes T shift ret θ r ↔
          MichelPrescribedSigns.angleTest T shift ret θ)) ∧
      (∀ U : Set ℝ, IsPreconnected U → U ⊆ Set.Ioo (0 : ℝ) Real.pi →
        Disjoint U (MichelPrescribedSigns.angleGrid (n + 1)) →
        ∀ θ φ : ℝ, θ ∈ U → φ ∈ U → ∀ r t : ℝ, 0 < r → 0 < t →
          (MichelPrescribedSigns.realizes T shift ret θ r ↔
            MichelPrescribedSigns.realizes T shift ret φ t))
