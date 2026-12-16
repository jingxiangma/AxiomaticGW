/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.CurveClassAdapter
public import AxiomaticGW.GKM.CurveClassGenusTwoSewing
public import AxiomaticGW.GKM.CurveClassWindow
public import AxiomaticGW.GKM.CurveClassWindowCongr
public import AxiomaticGW.GKM.DescendantSpecialization
public import AxiomaticGW.GKM.EllipticCoverContribution
public import AxiomaticGW.GKM.EllipticCoverInventory
public import AxiomaticGW.GKM.EllipticCoverStabilization
public import AxiomaticGW.GKM.EllipticPairCover
public import AxiomaticGW.GKM.EllipticPairEvaluation
public import AxiomaticGW.GKM.EllipticPairForget
public import AxiomaticGW.GKM.EllipticPairIteration
public import AxiomaticGW.GKM.EllipticPairStabilization
public import AxiomaticGW.GKM.EllipticPairVolumes
public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliJet
public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliTaylor
public import AxiomaticGW.GKM.Fixtures.ClassicalQuadraticFactors
public import AxiomaticGW.GKM.Fixtures.EllipticCoverComparison
public import AxiomaticGW.GKM.Fixtures.EllipticCoverFan
public import AxiomaticGW.GKM.Fixtures.EllipticCoverHodge
public import AxiomaticGW.GKM.Fixtures.EllipticCoverWall
public import AxiomaticGW.GKM.Fixtures.EllipticPairBernoulliDivisors
public import AxiomaticGW.GKM.Fixtures.EllipticPairCalibration
public import AxiomaticGW.GKM.Fixtures.EllipticPairClassDetection
public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalComparison
public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalEquality
public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalMoments
public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalTop
public import AxiomaticGW.GKM.Fixtures.EllipticPairContraction
public import AxiomaticGW.GKM.Fixtures.EllipticPairDescendant
public import AxiomaticGW.GKM.Fixtures.EllipticPairDivisorGeometry
public import AxiomaticGW.GKM.Fixtures.EllipticPairFan
public import AxiomaticGW.GKM.Fixtures.EllipticPairFrame
public import AxiomaticGW.GKM.Fixtures.EllipticPairGW
public import AxiomaticGW.GKM.Fixtures.EllipticPairHodge
public import AxiomaticGW.GKM.Fixtures.EllipticPairLinearTrace
public import AxiomaticGW.GKM.Fixtures.EllipticPairLinearWalls
public import AxiomaticGW.GKM.Fixtures.EllipticPairPacket
public import AxiomaticGW.GKM.Fixtures.EllipticPairPacketClass
public import AxiomaticGW.GKM.Fixtures.EllipticPairPacketMoments
public import AxiomaticGW.GKM.Fixtures.EllipticPairPrimaryDivisor
public import AxiomaticGW.GKM.Fixtures.EllipticPairPrimaryIntegral
public import AxiomaticGW.GKM.Fixtures.EllipticPairPrimaryTop
public import AxiomaticGW.GKM.Fixtures.EllipticPairProjector
public import AxiomaticGW.GKM.Fixtures.EllipticPairQuadraticAlgebra
public import AxiomaticGW.GKM.Fixtures.EllipticPairQuadraticTrace
public import AxiomaticGW.GKM.Fixtures.EllipticPairQuadraticWalls
public import AxiomaticGW.GKM.Fixtures.EllipticPairRecursion
public import AxiomaticGW.GKM.Fixtures.EllipticPairStep
public import AxiomaticGW.GKM.Fixtures.EllipticPairTail
public import AxiomaticGW.GKM.Fixtures.EllipticPairTailFan
public import AxiomaticGW.GKM.Fixtures.EllipticPairTailGeometry
public import AxiomaticGW.GKM.Fixtures.EllipticPairTailTrace
public import AxiomaticGW.GKM.Fixtures.EllipticPairTailWalls
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopContraction
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopContractionData
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopFactors
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopFrame
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopIntegral
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopProfiles
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopVolumeSmooth
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopVolumes
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopWeights
public import AxiomaticGW.GKM.Fixtures.GeneratorCalibration
public import AxiomaticGW.GKM.Fixtures.GeneratorCalibrationTails
public import AxiomaticGW.GKM.Fixtures.GeneratorClassImport
public import AxiomaticGW.GKM.Fixtures.GeneratorClassical
public import AxiomaticGW.GKM.Fixtures.GeneratorDivisor
public import AxiomaticGW.GKM.Fixtures.GeneratorDivisorWeights
public import AxiomaticGW.GKM.Fixtures.GeneratorEllipticComparison
public import AxiomaticGW.GKM.Fixtures.GeneratorEllipticDescendant
public import AxiomaticGW.GKM.Fixtures.GeneratorEllipticImport
public import AxiomaticGW.GKM.Fixtures.GeneratorEllipticPrimary
public import AxiomaticGW.GKM.Fixtures.GeneratorEllipticZero
public import AxiomaticGW.GKM.Fixtures.GeneratorFirstWindow
public import AxiomaticGW.GKM.Fixtures.GeneratorGraphAgreement
public import AxiomaticGW.GKM.Fixtures.GeneratorGraphProjection
public import AxiomaticGW.GKM.Fixtures.GeneratorImportedCalibration
public import AxiomaticGW.GKM.Fixtures.GeneratorPairClass
public import AxiomaticGW.GKM.Fixtures.GeneratorPairComparison
public import AxiomaticGW.GKM.Fixtures.GeneratorPairImport
public import AxiomaticGW.GKM.Fixtures.GeneratorProjection
public import AxiomaticGW.GKM.Fixtures.GeneratorQuadraticContraction
public import AxiomaticGW.GKM.Fixtures.GeneratorQuadraticFactors
public import AxiomaticGW.GKM.Fixtures.GeneratorQuadraticIntegral
public import AxiomaticGW.GKM.Fixtures.GeneratorTop
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassSpecialization
public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveFirst
public import AxiomaticGW.GKM.Fixtures.GiventalGenusTwoHandleCutVolumes
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllComparison
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllOrdinary
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllPrimitive
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllRecurrence
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllTails
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAmplitude
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoComparison
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoCubic
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoDecorations
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoElliptic
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFan
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFirst
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFirstFan
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFirstFlags
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFlags
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoHighFan
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoHighPacket
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoHighQueries
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoHigher
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoHigherFan
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoHigherFlags
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoImport
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedComparison
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedCubic
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedCubicSupport
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSubmitted
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedDoubleCover
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedExpansion
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedHigher
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedLinear
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedQuadratic
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedPacket
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedPrecision
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedReduction
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTails
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoOneDegrees
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoOnePower
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoOnePushforward
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoOneSymmetry
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoOrderedDegrees
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoOrdinary
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairCollect
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairComparison
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairContraction
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairCycle
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairDiagonal
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairDoubleSeries
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairEndPower
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairEndPowerSeries
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairFan
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairFirst
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairFirstFan
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairFirstOrdinary
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairFlags
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairIteration
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairMiddlePower
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairMiddleSeries
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairMoments
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairNormal
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairNumbers
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairOneFlag
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairOrdinary
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPacket
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPowerBinding
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPowerDifference
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPowerFan
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPowerRows
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPowerStep
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPrimitiveWall
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairProfiles
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPushforward
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairRaised
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairRationalDegrees
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairRaw
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairReduction
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairRegression
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairResidual
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairResidualSum
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairResult
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairSingleSeries
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairSmallDegrees
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairSource
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStar
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStarPower
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStarPowerData
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStarPowerRetained
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStarPowerSection
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStarPowerSeries
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStarPowerStep
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStarPowerTrace
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairStepWeights
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairSupport
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairSymmetry
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTermDegrees
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTips
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTrace
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTraceDivisor
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTraceWeights
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTransfer
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairVertexDegrees
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairZero
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoQueries
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoSupport
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTailSupport
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTailUniqueness
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTailWeights
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTails
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTensor
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTransport
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoWallEuler
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoWallFactors
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoWindow
public import AxiomaticGW.GKM.Fixtures.MarkedClassicalQuadratic
public import AxiomaticGW.GKM.Fixtures.MarkedClassicalWeights
public import AxiomaticGW.GKM.Fixtures.MarkedCubicColumns
public import AxiomaticGW.GKM.Fixtures.MarkedCubicCount
public import AxiomaticGW.GKM.Fixtures.MarkedCubicExcess
public import AxiomaticGW.GKM.Fixtures.MarkedCubicFrame
public import AxiomaticGW.GKM.Fixtures.MarkedProjectorComparison
public import AxiomaticGW.GKM.Fixtures.MarkedProjectorDegrees
public import AxiomaticGW.GKM.Fixtures.MarkedProjectorLow
public import AxiomaticGW.GKM.Fixtures.PrimitiveBlowupPacket
public import AxiomaticGW.GKM.Fixtures.PrimitiveClassicalGraph
public import AxiomaticGW.GKM.Fixtures.PrimitiveCohFTWindow
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicAction
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicActionRows
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicAdjoint
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicBackground
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicBinding
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicBridgeCut
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicBridgeOrbits
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicBridgePairing
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicCalibration
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicCarriedPairing
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicClassClosure
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicClassComparison
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicClassicalFactors
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicClassicalLeg
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicComparison
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicConnection
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicCovers
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicDescendant
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicDiagonal
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicDiagonalEdge
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEdgeSeries
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticClassical
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticComparison
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticExpansion
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticFormula
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticOrbits
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticPowers
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticPrecision
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticPush
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticSources
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticWeight
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicExpansion
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicFlag
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicFan
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicForget
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicForgottenPairing
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicGeometry
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicGraphVariation
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicImported
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicKappa
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicKappaComparison
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicKappaSource
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicKappaWeight
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicLegVariation
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicLocalization
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicLoop
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMarkedLeg
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMarkedPrecision
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMarkedReduction
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMarkedResidual
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMarkedStrata
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMixed
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMoment
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMomentReplay
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicNode
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicNodeSeries
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicOneMark
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicOriented
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicPacketEdge
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicPairSource
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicPieces
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicNativeTails
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicPowers
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicSubmitted
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicProjector
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicProjectorWeight
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicRealization
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicResponse
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicSingleSource
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicSmooth
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicSplit
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicStabilization
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicTailBaseChange
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicTailColumns
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicTermwise
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicTransport
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicVertex
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicVertexVariation
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicWall
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicWindow
public import AxiomaticGW.GKM.Fixtures.PrimitiveDimensionTwoSewing
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticFlatUnit
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticSpecialization
public import AxiomaticGW.GKM.Fixtures.PrimitiveFivePointBoundary
public import AxiomaticGW.GKM.Fixtures.PrimitiveFivePointCancellation
public import AxiomaticGW.GKM.Fixtures.PrimitiveFivePointSmooth
public import AxiomaticGW.GKM.Fixtures.PrimitiveFlatSewing
public import AxiomaticGW.GKM.Fixtures.PrimitiveFlatUnit
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketEllipticClass
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketEllipticGW
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketEllipticHigher
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketOrdinary
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketThreePoint
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticAdjoint
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticClassComparison
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticClassical
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticCoefficients
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticComparison
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticContraction
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticContractionData
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticContractionFactors
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticDescendantClass
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticDivisor
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticDivisorWeights
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticExtraction
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticIntegral
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticLoop
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticMixed
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticMoments
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticPair
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticTail
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticTailWeights
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticTop
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticTransport
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticUnitIntegral
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticWindow
public import AxiomaticGW.GKM.Fixtures.PrimitiveRationalFlatUnit
public import AxiomaticGW.GKM.Fixtures.PrimitiveSmallSplits
public import AxiomaticGW.GKM.Fixtures.PrimitiveUnitGeometry
public import AxiomaticGW.GKM.Fixtures.SubmittedCalibration
public import AxiomaticGW.GKM.Fixtures.SurfaceClassicalFrame
public import AxiomaticGW.GKM.Fixtures.SurfaceGenusTwoGeometry
public import AxiomaticGW.GKM.Fixtures.SurfaceGenusTwoPacket
public import AxiomaticGW.GKM.Fixtures.SurfaceHodgeCohFT
public import AxiomaticGW.GKM.Fixtures.SurfacePacketWindow
public import AxiomaticGW.GKM.Fixtures.SurfaceQuadraticWindow
public import AxiomaticGW.GKM.Fixtures.SurfaceUnstableTail
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoColumns
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoComparison
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoCubic
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoDescendant
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoDiagonal
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoDiagonalLower
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoDiagonalProfile
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoDiagonalQuadratic
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoFactors
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoFrame
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoHodge
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoHodgeSquare
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoNodal
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoRaw
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoRelations
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoWeights
public import AxiomaticGW.GKM.GiventalBoundaryPullback
public import AxiomaticGW.GKM.GiventalBoundaryType
public import AxiomaticGW.GKM.GiventalBridgeGluing
public import AxiomaticGW.GKM.GiventalBridgeSwap
public import AxiomaticGW.GKM.GiventalBridgeTransport
public import AxiomaticGW.GKM.GiventalCubicEdge
public import AxiomaticGW.GKM.GiventalCutStabilizer
public import AxiomaticGW.GKM.GiventalDiagonalGraph
public import AxiomaticGW.GKM.GiventalDimensionOneSewing
public import AxiomaticGW.GKM.GiventalDivisorStrata
public import AxiomaticGW.GKM.GiventalEllipticCleanIntersection
public import AxiomaticGW.GKM.GiventalEllipticNodeAmbient
public import AxiomaticGW.GKM.GiventalEllipticBranchMonomial
public import AxiomaticGW.GKM.GiventalEllipticHandleTestSewing
public import AxiomaticGW.GKM.GiventalEllipticPair
public import AxiomaticGW.GKM.GiventalEllipticPairGluing
public import AxiomaticGW.GKM.GiventalEllipticReglue
public import AxiomaticGW.GKM.GiventalEllipticSelfPullback
public import AxiomaticGW.GKM.GiventalEllipticTailCoefficients
public import AxiomaticGW.GKM.GiventalEllipticTailGeometry
public import AxiomaticGW.GKM.GiventalEllipticTailGeometryData
public import AxiomaticGW.GKM.GiventalEllipticTailPullback
public import AxiomaticGW.GKM.GiventalEllipticTwoGeometricSewing
public import AxiomaticGW.GKM.GiventalFivePointCoefficients
public import AxiomaticGW.GKM.GiventalFivePointFrame
public import AxiomaticGW.GKM.GiventalFivePointGeometry
public import AxiomaticGW.GKM.GiventalFivePointGeometryData
public import AxiomaticGW.GKM.GiventalFivePointLabels
public import AxiomaticGW.GKM.GiventalFivePointPullback
public import AxiomaticGW.GKM.GiventalFivePointTopExtraction
public import AxiomaticGW.GKM.GiventalFivePointTopFrame
public import AxiomaticGW.GKM.GiventalFivePointTopFrameColumns
public import AxiomaticGW.GKM.GiventalFivePointTopFrameCount
public import AxiomaticGW.GKM.GiventalFivePointTopFrameLabels
public import AxiomaticGW.GKM.GiventalFivePointTopIntegral
public import AxiomaticGW.GKM.GiventalFivePointTopIntegralVolumes
public import AxiomaticGW.GKM.GiventalFivePointTopMass
public import AxiomaticGW.GKM.GiventalFivePointTopWeights
public import AxiomaticGW.GKM.GiventalFivePointUnitAlgebra
public import AxiomaticGW.GKM.GiventalFivePointUnitContraction
public import AxiomaticGW.GKM.GiventalFivePointUnitPairs
public import AxiomaticGW.GKM.GiventalFivePointVolumes
public import AxiomaticGW.GKM.GiventalGenusTwoBoundary
public import AxiomaticGW.GKM.GiventalGenusTwoBridgeSewing
public import AxiomaticGW.GKM.GiventalGenusTwoBridgeTrace
public import AxiomaticGW.GKM.GiventalGenusTwoContraction
public import AxiomaticGW.GKM.GiventalGenusTwoDivisors
public import AxiomaticGW.GKM.GiventalGenusTwoFrame
public import AxiomaticGW.GKM.GiventalGenusTwoHandleCut
public import AxiomaticGW.GKM.GiventalGenusTwoHandleCutCoefficients
public import AxiomaticGW.GKM.GiventalGenusTwoHandleCutGeometry
public import AxiomaticGW.GKM.GiventalGenusTwoHandleCutLower
public import AxiomaticGW.GKM.GiventalGenusTwoHandleCutTop
public import AxiomaticGW.GKM.GiventalGenusTwoHandleMoments
public import AxiomaticGW.GKM.GiventalGenusTwoHandleMomentsDivisors
public import AxiomaticGW.GKM.GiventalGenusTwoHandleSewing
public import AxiomaticGW.GKM.GiventalGenusTwoHandleTop
public import AxiomaticGW.GKM.GiventalGenusTwoHodge
public import AxiomaticGW.GKM.GiventalGenusTwoRelations
public import AxiomaticGW.GKM.GiventalGenusTwoTrace
public import AxiomaticGW.GKM.GiventalGenusTwoTraceEdge
public import AxiomaticGW.GKM.GiventalGenusTwoWeights
public import AxiomaticGW.GKM.GiventalGraphInduction
public import AxiomaticGW.GKM.GiventalGraphNode
public import AxiomaticGW.GKM.GiventalHandleDoubleLoop
public import AxiomaticGW.GKM.GiventalKappaCount
public import AxiomaticGW.GKM.GiventalKappaInsert
public import AxiomaticGW.GKM.GiventalKappaInsertGluing
public import AxiomaticGW.GKM.GiventalKappaRealization
public import AxiomaticGW.GKM.GiventalKappaTransfer
public import AxiomaticGW.GKM.GiventalNodalHandlePullback
public import AxiomaticGW.GKM.GiventalNodeLeg
public import AxiomaticGW.GKM.GiventalNodeOrbits
public import AxiomaticGW.GKM.GiventalNovikovClassical
public import AxiomaticGW.GKM.GiventalNovikovClassicalLift
public import AxiomaticGW.GKM.GiventalNovikovCubic
public import AxiomaticGW.GKM.GiventalNovikovFramePrecision
public import AxiomaticGW.GKM.GiventalNovikovInverse
public import AxiomaticGW.GKM.GiventalNovikovQuadratic
public import AxiomaticGW.GKM.GiventalNovikovRestriction
public import AxiomaticGW.GKM.GiventalNovikovTopological
public import AxiomaticGW.GKM.GiventalPrimitiveBridge
public import AxiomaticGW.GKM.GiventalPrimitiveBridgeOrder
public import AxiomaticGW.GKM.GiventalPrimitiveCoefficient
public import AxiomaticGW.GKM.GiventalPrimitiveColor
public import AxiomaticGW.GKM.GiventalPrimitiveCrossingIso
public import AxiomaticGW.GKM.GiventalPrimitiveCut
public import AxiomaticGW.GKM.GiventalPrimitiveEllipticCut
public import AxiomaticGW.GKM.GiventalPrimitiveKappa
public import AxiomaticGW.GKM.GiventalPrimitiveLegRealization
public import AxiomaticGW.GKM.GiventalPrimitiveLegSum
public import AxiomaticGW.GKM.GiventalPrimitiveMetric
public import AxiomaticGW.GKM.GiventalPrimitiveOrbit
public import AxiomaticGW.GKM.GiventalPrimitiveVariation
public import AxiomaticGW.GKM.GiventalQuadraticTranslation
public import AxiomaticGW.GKM.GiventalRationalTailDecoratedCrossing
public import AxiomaticGW.GKM.GiventalRationalTailNested
public import AxiomaticGW.GKM.GiventalRefinementPacket
public import AxiomaticGW.GKM.GiventalRationalTailRestriction
public import AxiomaticGW.GKM.GiventalSeparatingCut
public import AxiomaticGW.GKM.GiventalSharedEdgeRealization
public import AxiomaticGW.GKM.GiventalSmallSplits
public import AxiomaticGW.GKM.GiventalSeparatingStabilizer
public import AxiomaticGW.GKM.GiventalTailSewing
public import AxiomaticGW.GKM.GiventalTestPrecision
public import AxiomaticGW.GKM.GiventalTopSewing
public import AxiomaticGW.GKM.GiventalTranslatedVertexEvaluation
public import AxiomaticGW.GKM.GiventalUnitTranslation
public import AxiomaticGW.GKM.PacketBasisComparison
public import AxiomaticGW.GKM.PacketClassImport
public import AxiomaticGW.GKM.PacketDescendantPrecision
public import AxiomaticGW.GKM.PacketPrimitivePair
public import AxiomaticGW.GKM.SingleCoverInventory
public import AxiomaticGW.GKM.StableLocusStabilization
public import AxiomaticGW.GKM.SurfaceBasisContraction
public import AxiomaticGW.GKM.SurfaceEllipticTailCut
public import AxiomaticGW.GKM.SurfaceEllipticTailSewing
public import AxiomaticGW.GKM.SurfaceFivePointCut
public import AxiomaticGW.GKM.SurfaceFivePointSewing
public import AxiomaticGW.GKM.SurfaceFlatDimensionTwo
public import AxiomaticGW.GKM.SurfaceFlatFourPoint
public import AxiomaticGW.GKM.SurfaceFlatHandle
public import AxiomaticGW.GKM.SurfaceFlatHandleTensor
public import AxiomaticGW.GKM.SurfaceFlatMetric
public import AxiomaticGW.GKM.SurfaceFlatPairing
public import AxiomaticGW.GKM.SurfaceFlatSeparating
public import AxiomaticGW.GKM.SurfaceFlatSmallSplits
public import AxiomaticGW.GKM.SurfaceFlatUnit
public import AxiomaticGW.GKM.SurfaceFlatUnitTop
public import AxiomaticGW.GKM.SurfaceFourPointCut
public import AxiomaticGW.GKM.SurfaceGenusTwoHandleSewing
public import AxiomaticGW.GKM.SurfaceGenusTwoSeparatingCut
public import AxiomaticGW.GKM.SurfaceGenusTwoSeparatingElliptic
public import AxiomaticGW.GKM.SurfaceGenusTwoSeparatingGeometry
public import AxiomaticGW.GKM.SurfaceGenusTwoSeparatingPullback
public import AxiomaticGW.GKM.SurfaceGenusTwoSeparatingSewing
public import AxiomaticGW.GKM.SurfaceGenusTwoSeparatingWeights
public import AxiomaticGW.GKM.SurfacePacketBoundaryTest
public import AxiomaticGW.GKM.SurfaceEdgeProduct
public import AxiomaticGW.GKM.SurfacePacketCrossedComparison
public import AxiomaticGW.GKM.GiventalSeparatingExternalComparison
public import AxiomaticGW.GKM.SurfacePacketDecoratedTailRemainder
public import AxiomaticGW.GKM.SurfacePacketCycleCut
public import AxiomaticGW.GKM.SurfacePacketDivisorUnit
public import AxiomaticGW.GKM.SurfacePacketEllipticNodeTerm
public import AxiomaticGW.GKM.SurfacePacketEllipticFirstOrder
public import AxiomaticGW.GKM.SurfacePacketLocalizationComparison
public import AxiomaticGW.GKM.SurfacePacketMetricContraction
public import AxiomaticGW.GKM.SurfacePacketEllipticPairing
public import AxiomaticGW.GKM.SurfacePacketNestedComparison
public import AxiomaticGW.GKM.SurfacePacketNodalComparison
public import AxiomaticGW.GKM.SurfacePacketRationalComparison
public import AxiomaticGW.GKM.SurfacePacketSeparatingEdges
public import AxiomaticGW.GKM.SurfacePacketSmoothPullback
public import AxiomaticGW.GKM.SurfacePacketUnit
public import AxiomaticGW.GKM.SurfaceQuadraticUnit
public import AxiomaticGW.GKM.SurfaceSeparatingConvolution
public import AxiomaticGW.GKM.SurfaceSeparatingRelabel
public import AxiomaticGW.GKM.SurfaceSeparatingSwap
public import AxiomaticGW.GKM.SurfaceSeparatingWeights
public import AxiomaticGW.GKM.SurfaceSmallSplitGeometry
public import AxiomaticGW.GKM.SurfaceSmallSplits

/-! # Semisimple GKM input for GW reconstruction

This entry point exposes the native tangent Hodge theory, the finite action on
decorated strata in a moving idempotent basis, the geometric single-wall
classes, the four-point flat unit, the geometric translated vertices, and
boundary sewing for the twice-marked elliptic curve. Individual decorated
rational-tail summands can be isolated and restricted in a submitted surface
packet. The full ordered refinement realizes on each normalization, and the
smooth-vertex term has a geometric comparison for all positive kappa powers
and labelled cotangents. Crossed rational tails have zero geometric pullback.
For a marked split restricted to itself, each of the two new node cotangents
occurs with coefficient minus one. If either side is rational, this agrees
with geometric self-restriction. The finite coverage criterion describes which
remaining nodal comparisons a given curve coefficient needs. The classical
limit of a moving packet recovers its field-valued graph action. In the three
first positive energy windows it recovers the signed toric Bernoulli graph in
surface coordinates through stable dimension one.

At any stable genus and arity, top-degree cotangent ancestors factor through
the moving topological theory. The geometric unit and both ordered boundary
pullbacks agree with this theory against top-degree tests. On the primitive
one-marked elliptic base, the two-point operator, signed classical graph and
two held tautological relations evaluate the complete one-cotangent packet
under explicit realization hypotheses.
Genus-one reconstruction identifies its ordinary specialization with the stable-map invariant.

One degree below the top of an elliptic handle normalization, the entire
tested surface packet reduces to explicit moving divisor weights times rational
cotangent intersection numbers. The precision comparison needs the loop through
degree one and the translation through degree two for this test at every arity.
At every order the full cycle sector of an imported packet is a single weighted
raw normalization pushforward. It vanishes on elliptic handles against ambient
pullback tests. At first order the entire elliptic packet has the same formal
and geometric class pullback at every stable arity. The calculation includes
the signed self-intersection and all labelled rational tails. In the original
surface basis this restriction equals the rational graph sum contracted with
the certified moving inverse metric. In the submitted basis this is a sum
over both ordered surface states and all effective splittings of the curve
between the inverse surface metric and the rational packet. For a genus-two handle, one primitive
self-Gysin identity controls the full one-marked cycle restriction. The Picard
and Hodge comparisons and mixed gluing compute its ambient tests at every arity.
The entire first-order packet satisfies the flat-unit law at every stable
arity. Higher-order packets satisfy it against tests leaving at most one
degree on the space with the added marking. The ordered three-component rational subtail
has a single transverse refinement of multiplicity one when its main and
middle carry old markings. Its realized tensor agrees with geometric pullback.
External cotangent powers pass through both ordered cuts. On an elliptic
handle every κ-free rational tail has a geometric comparison, including
asymmetric powers at its attaching flags. The finite surface action also has a raw
class in the same coefficient module as
localized fixed-locus expressions. A checked combination of rational tautological
rows compares the two realized classes. A power at either opened branch of
the normalization can be expanded into an explicitly labelled sum of rational
boundary integrals for the full finite packet.

For rational localization loci the proper forgetful tower removes auxiliary
flags. For a genus-zero effective generator, the marked single-cover list
checks all incidences in the given wall table. In the first positive energy
window the complete moving three-point tensor specializes to the ordinary
primary value. The calibrated action handles zero or one cotangent at each
of the three markings under the stated stable-map intersection laws.

For a one-marked elliptic cover in a generator class, the full Hodge and
smoothing expansion retains the fundamental and cotangent coefficients
after proper stabilization. Under the elliptic realization laws, the
calibrated primitive graph gives the same class for every cotangent power.
From power two onward two adjacent raised columns suffice. The integral
agrees with the full packet descendant in the first positive energy window.
The ordinary comparison also covers the ruling beyond that window.

At two labelled markings each oriented wall has four distributions.
The stabilized primary fan and the two series of raised columns determine
the entire class at arbitrary powers. A certified moving frame and jet
through order two can be compared using a finite classical basis test and,
through total power two, the primary fan. The stable-map interpretation uses
the primary localization comparison, the classical Hodge class, the
equivariant pairing and the consumed genus-zero columns. The ordinary
comparison is checked separately for each submitted request.

In the first positive energy window, the normalized resolvent recurrence
and the signed metric identity determine the quadratic loop. Its cubic
translation satisfies the flat-unit equation. At zero curve this jet agrees
with the Bernoulli graph through dimension two. A mixed Hodge row detects
the order of multiplication. The six elementary strata give
the five classical tests of positive cotangent degree. Nineteen top
strata give the unweighted cancellation. The integrated primitive packet
agrees with the fan for every ordered pair of powers under the stated
geometric operations, without a primary class comparison hypothesis.
The rational-tail contribution agrees separately. Assuming integration
detects degree two, both the primitive primary and the calibrated
descendant agree with the full stabilized class before integration.

For any retained Mori generator, projection to the constant and generator
coefficients preserves the graph class at that generator. Two order-two
packets matching the native projected data give the same surface class
through stable dimension two, even at different energy bounds. On F₁ this
includes the ruling at energy two. The separate class twice the exceptional
curve receives an additional splitting into two exceptional curves.

At each such generator the projected packet agrees with the integrated
elliptic fan for one or two labelled markings at arbitrary powers. At
one marking only two adjacent tail orders can survive. At two markings
the class comparison also uses top-degree detection. For an imported
fixed-point CohFT it suffices to compare the two primary tensors on the
restriction columns at zero and the chosen generator, together with its
two-point operators through the larger power. Equivalently, the latter
can be checked after lowering against each ordered basis state using the
imported pairing. These comparisons are geometric inputs. The result
uses the ungraded curve-class reduction. More generally,
`FixedPointClassInput.reduce_eq_packet` compares a stable descendant
at any retained curve by testing primary classes on the restriction
columns and the two-point operators on pairs of basis states. Only
effective summands of the requested curve enter these comparisons.
At twice the exceptional class on the first blowup, the first three
positive Taylor matrices are checked against the lowered archive and
specialize to the reconstructed ordinary operators. The identification
of those tables and primary tensors with geometric inputs is explicit.

The accepted Euler metric gives the same perfect pairing for the flat
packet tensor and the transported class family. At a handle the curve
degree is unchanged. At a separating node the degree splits only between
the two components. These contraction formulas work at every jet order.
For each surface a jet of order at least two with the accepted constant
metric and unit satisfies the laws through dimension two at every retained
curve under the stated realization hypotheses. The separating sum at twice
the exceptional class on the first blowup includes both exterior terms
and the contraction of two exceptional coefficients.
The constant unit gives the accepted pairing at curve zero on the
three-point curve. Its insertion is the forgetful pullback through
dimension two, assuming detection of degree two by integration on
the five-point rational and two-point elliptic spaces.
`CurveClassWindow.Laws` packages all six identities on this range.

`CurveClassWindow.GenusTwoSewing` records the two ordered restrictions
of the unmarked genus-two tensor. `flatTensor_genusTwoSewing` derives
these identities from the elliptic data and `GenusTwoGeometry`. Both
normalizations have dimension two. The additional ambient degree needs
the cubic loop and quartic translation, and is invisible to either cut.

At curve zero, `UnmarkedGenusTwo.comparison` identifies the entire
order-three Bernoulli graph sum with the tangent Hodge theory. The
proof uses the ordered boundary laws, three additional geometric
relations, the Mumford square identity and top degree detection.
The tangent replay transports this equality to the original surface basis.

`PrimitiveNovikovWindow.certified_three` checks a cubic candidate
through the first positive energy, including its quartic translation.
`PrimitiveCubicTransport.existsUnique` proves algebraic uniqueness for
the normalized commutator with an extension to the next order.
`PrimitiveCubicConnection.existsUnique` derives the same characterization
from the matrix equation in the moving spectral basis.
`PrimitiveCubicResponse.variation_iff` gives an independent test per
retained curve using a marked genus-two pairing.
`PrimitiveCubicBinding.archive_iff` isolates this response from the full
first moment and compares it with the signed native projector sums.
`PrimitiveCubicGeometry.descendant_iff` transports the test to a supplied
CohFT under the degree-zero graph and positive-curve ancestor comparisons.
`PrimitiveCubicAction.specializes` derives the ancestor pairing from the
class formula through codimension three and degree-zero vertex moments.
`PrimitiveCubicClassComparison.through_three` proves this comparison for
the stabilized fixed-locus sum before integration.
`PrimitiveCubicTermwise.resolution` decomposes that class in the native order
and verifies each nonzero archive entry separately.
`PrimitiveCubicRealization.Geometry.specializes` derives the source moments
and reduces the positive-curve hypothesis to virtual localization through
codimension three.
`PrimitiveCubicImported.graph` identifies the submitted truncated graph sum
with the normalized packet on the same window. Its `entries` theorem checks
the marked inverse leg, unit translation and each ordered cubic edge.
`PrimitiveCubicGraphVariation.decomposition` splits the full coefficient
through order three into single-color and separating-edge contributions.
`PrimitiveCubicMarkedReduction.reduction` recovers the genus-two motion and
marked cotangent multiplication, with explicit kappa insertions and elliptic
cut orbits. `GiventalKappaCount.duality` transfers the two symmetry divisors
and `GiventalKappaRealization.insertion_eq` proves kappa multiplication by
induction on decorated strata. `PrimitiveCubicEllipticOrbits.equivalence`
identifies the ordered elliptic sources. Under the stated curve laws,
elliptic top-degree detection and base change of rational strata,
`MarkedProjectorComparison.classical` recovers the curve-zero projector.
`PrimitiveCubicClassClosure.truncated_of_strata` proves equality to the
stabilized fixed loci modulo degree four. `PrimitiveCubicFan.packet` gives
the same comparison over all native walls selected by the full curve,
using the exact reindexing in `PrimitiveCubicFan.stabilized_eq`.
`PrimitiveCubicCalibration.calibration`
lowers the reconstructed two-point column to the one-edge toric sum.
With virtual localization, regular base change of the complete virtual
classes and the ordinary rational-tail law, `PrimitiveCubicDescendant.invariant_of_top`
specializes the pairing to the rational stable-map invariant. Only the
ordinary GW theory uses the virtual dimension grading.
`PrimitiveCubicPowers.invariant` extends the pairing to every positive
cotangent power, with at most five classical terms. The corresponding
raised columns specialize by `PrimitiveCubicTailColumns.column_of_wdvv`.
`PrimitiveCubicZero.zero_eq` identifies the complete classical graph with
its cubic tensor. `PrimitiveCubicSubmitted.invariant` then uses the same
submitted jet for the positive ancestor and all curve-zero tails.
`IncomingCalibrationOperators.operator_eq` checks the actual raised entries
at the six generator curves. Its `primitive_sewing` and `composite_sewing`
check the incoming matrices in the linear and nonlinear symplectic equations.
The equivalence `geometric_iff` states the remaining lowered two-point input.
`SubmittedCalibration.calibration` uses the accepted Euler pairing and one
ungraded two-point table per surface. Its primitive, composite and triple
sewing theorems check all retained coefficients on arbitrary states.
`CalibrationTriple.descendant_symplecticCoefficient` accounts for all ordered
cuts at (1,1,1), including the zero for the disconnected exceptional sum
derived under the connected-support localization hypothesis.
At the third descendant, the submitted metric
identifies the three native operators with the rational-tail operators by
`PrimitiveCubicNativeTails.operator_iff`. Its `value_eq` substitutes all
three columns in the tensor expression before ordinary specialization.
`HirzebruchTwoCubic.symplectic_double` and `unit_double` expose the interior
splitting E + E in the cubic loop and quartic translation at energy two.
`HirzebruchTwoTransport.unique` proves uniqueness through order three
for a fixed moving frame with simple classical spectrum, prescribed
curve-zero series and the normalized connection equations.
`HirzebruchTwoTransport.translation_of_loop` and `flatTensor_of_loop`
determine the translation through order four and the class-valued tensor
through dimension three. On the one-marked genus-two space, `marked_mod_top`
compares with any higher-order solution modulo degree four. The comparison
becomes exact after a positive cotangent factor by `marked_mul_psi`.
`HirzebruchTwoMarkedPacket.completed_eq_full` retains the two primary
contributions at the final tail order and proves equality of the assembled
classes before integration. Its `integrate_completed` theorem computes the
stable packet recursion. Separately, `HirzebruchTwoMarkedTails.checked_of_wdvv`
specializes the expression built from the actual virtual classes at zero,
E and 2E to the labelled ordinary descendant under regular base change and
the surface reconstruction laws.
`HirzebruchTwoMarkedReduction.class_eq` replaces the positive-test tails
by the constant and primitive graph calculations. The last tail is kept
in the class. Its integral specializes to zero by `final_order`. The
reduction alone retains the actual 2E virtual pushforward.
`HirzebruchTwoMarkedSupport.covers_unique` and `realized` classify the
thirty fixed loci. `HirzebruchTwoMarkedExpansion.through_three` expresses
the fixed sum through codimension three using the classical projectors,
κ, cotangent and elliptic boundary classes. The fixed sum and cubic jet
agree in degree zero by `HirzebruchTwoMarkedComparison.projected`.
With virtual localization and regular base change, its `checked_of_wdvv`
compares the packet with the labelled ordinary descendant for powers
at least four. With the projector disjointness and realization laws,
`HirzebruchTwoMarkedLinear.linear` also proves equality in degree one.
Its `checked_of_wdvv` then includes the third power.
For the seventeen codimension-two columns, `HirzebruchTwoMarkedQuadratic.through_two`
combines both graph calculations with the packet coefficient checks.
Its `checked_of_wdvv` includes the second power. In degree three the
fixed sum has the 49 coefficients of `HirzebruchTwoMarkedFanCubic.cubic`,
using two explicit relations in the existing cubic presentation.
`HirzebruchTwoMarkedJetCubic.cubic` computes the packet in the same frame.
`HirzebruchTwoMarkedCubic.through_three` reduces comparison at the first
power to 196 scalar checks. `HirzebruchTwoMarkedCubicSupport.entry_zero`
and `weights_zero` discharge the line and point columns from the support
of the input coefficients. For the unit and exceptional divisor,
`entry_restrict` retains only the two wall colors, including mixed products.
The offline replay proves the remaining 98 ordered sums from 192
factor coefficients of the imported jet. The resulting class comparison
uses the same geometric inputs and applies before integration. It gives
the labelled descendant comparison at every positive cotangent power.
`HirzebruchTwoMarkedSubmitted.assembled_eq` also uses the submitted
curve-zero and exceptional rows, keeping the final geometric primary
at class level. Its `checked_of_wdvv` specializes the integral computed
from this single jet under the stated geometric hypotheses.

A full curve-class CohFT requires a single family satisfying the laws
at every energy and dimension bound. This extension and the identification
with virtual classes remain open.
-/
