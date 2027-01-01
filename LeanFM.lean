-- This module serves as the root of the `LeanFM` library.
-- Import modules here that should be built as part of the library.
-- the library itself, without its tests, which executables import (LeanFM/Library.lean)
import LeanFM.Library
-- reading logs by line ranges (clause selfhost.session.log-paging)
import LeanFM.LogIndexTests
-- claims over measured values (clause selfhost.mcp.logic.signal)
import LeanFM.SignalTests
import LeanFM.RunCheckTests
import LeanFM.ReduceTests
-- the session-type library and its tests (clauses selfhost.session.*)
-- the philosophy calculator example and its tests
-- the MCP session tools and their tests (clauses selfhost.mcp.session.*)
import LeanFM.SessionToolsTests
import LeanFM.Session.GenerativeTests
import LeanFM.Session.DecisionTests
import LeanFM.Session.ChainTests
import LeanFM.Session.SlaTests
import LeanFM.Session.WhereTests
import LeanFM.Session.TypesTests
import LeanFM.Session.RequirementMapsTests
import LeanFM.Session.CrashViewTests
import LeanFM.Session.ReadCheckTests
import LeanFM.Session.EnvelopeTests
import LeanFM.Session.ProtoTests
import LeanFM.Session.OAuthTests
import LeanFM.Session.LeanSyntaxTests
import LeanFM.SessionCtl.SpecCheckTests
import LeanFM.Session.ActorTests
import LeanFM.Session.LinkedTests
import LeanFM.Session.DerivedTests
import LeanFM.Session.LogSessionsTests
import LeanFM.Session.IdentityTests
import LeanFM.Session.UnitsTests
import LeanFM.Session.QuestionsTests
import LeanFM.SessionCtl.CtlScaleTests
import LeanFM.CallLimitsTests
import LeanFM.Session.LayoutTests
import LeanFM.SessionCtl.FaithfulTests
import LeanFM.SessionCtl.InstanceTests
import LeanFM.Session.DeploymentTests
import LeanFM.Session.RealizableTests
import LeanFM.Session.TlsTests
import LeanFM.Session.TransportTests
import LeanFM.Session.RefTests
import LeanFM.Session.LoopAfterTests
import LeanFM.SessionCtl.GroupTests
import LeanFM.Session.VersionTests
import LeanFM.Session.ExploreTests
import LeanFM.SecretsTests
import LeanFM.CheckMetricsTests
