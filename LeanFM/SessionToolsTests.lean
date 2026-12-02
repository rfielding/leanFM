import LeanFM.SessionToolsTests.Part1
import LeanFM.SessionToolsTests.Part2
import LeanFM.SessionToolsTests.Part3
import LeanFM.SessionToolsTests.Part4

/-! Tests for the MCP session tools (clause selfhost.mcp.session.tools). The checks are split into
four parts over one module of shared definitions (LeanFM/SessionToolsTests/Common.lean), so Lake
builds the parts in parallel (clause selfhost.build.changed-tests: the module took 83 s alone);
building this module builds them all, so every decision that names it still runs every check. -/
