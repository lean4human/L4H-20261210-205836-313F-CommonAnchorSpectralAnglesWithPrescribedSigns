-- trureturing-ref: d7e5477d10c6685cc0562e5a0c26df47c5dcb9e0
import Target
import D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles

open D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles
open D5.S3.Combinatorics.SpectralGraph.CommonAnchorPositiveMagnitudes
open D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid
open D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles

private theorem michel_signed_support_iff {n : ℕ} (T : Finset (Fin (n + 1)))
    (shift ret : Fin (n + 1) → ℝ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    MichelPrescribedSigns.signedSupport T shift ret A ↔ SignedSupport T shift ret A := by
  simp only [MichelPrescribedSigns.signedSupport, MichelPrescribedSigns.allowedArc,
    SignedSupport, ExactSupport, AllowedArc]

private theorem michel_scalar_test_iff {ι : Type*} (s c : ℝ) (b a : ι → ℝ) :
    signedAngleCriterion s c b a ↔ MichelPrescribedSigns.scalarTest s c b a := by
  unfold signedAngleCriterion MichelPrescribedSigns.scalarTest
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    refine ⟨⟨h₁, fun hs => ?_⟩, h₃⟩
    rcases h₂ hs with h | ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, k, hj, hk⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    refine ⟨⟨h₁, fun hs => ?_⟩, h₃⟩
    rcases h₂ hs with h | ⟨j, k, hj, hk⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨j, hj⟩, ⟨k, hk⟩⟩

private theorem michel_angle_test_iff {n : ℕ} (T : Finset (Fin (n + 1)))
    (shift ret : Fin (n + 1) → ℝ) (θ : ℝ) :
    AngleCriterion T shift ret θ ↔ MichelPrescribedSigns.angleTest T shift ret θ := by
  unfold AngleCriterion MichelPrescribedSigns.angleTest
  exact michel_scalar_test_iff _ _ _ _

private theorem michel_grid_disjoint {N : ℕ} {U : Set ℝ}
    (hU : Disjoint U (MichelPrescribedSigns.angleGrid N)) :
    Disjoint U (angleGrid N) :=
  hU

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ T hT shift ret hs ht
  have hs' : ∀ k, IsEdgeSign (shift k) := hs
  have ht' : ∀ k, IsEdgeSign (ret k) := ht
  constructor
  · intro θ r _ _ hr
    simpa only [MichelPrescribedSigns.realizes, michel_signed_support_iff,
      ← michel_angle_test_iff] using signed_spectral_angle T hT shift ret hs' ht' θ r hr
  · intro U hU hInside hGrid θ φ hθ hφ r t hr htpos
    have hGrid' := michel_grid_disjoint hGrid
    simpa only [MichelPrescribedSigns.realizes, michel_signed_support_iff] using
      signed_spectral_angle_iff_on_grid_cell T hT shift ret hs' ht'
        hU hInside hGrid' hθ hφ r t hr htpos
