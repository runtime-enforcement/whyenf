import os.path

from tqdm import tqdm
from time import sleep

class Tester:

    DEFAULT_N = 10
    # Each (config, scenario) restarts the Django server, so discard a few
    # requests first to fill OS/SQLite caches (and ramp the CPU clock, though
    # run_benchmark.sh also pins the governor to `performance`) before recording.
    WARMUP_ITERS = 5

    def __init__(self, title, App, Reporter, root_folder, policy, exe):
        self.App = App
        self.Reporter = Reporter
        self.title = title
        self.root_folder = root_folder
        self.reporter = None
        self.policy = policy
        self.exe = exe
        
    def test(self, N=DEFAULT_N, folder=None):
        data = []
        app = self.App()
        app.start(self.policy, self.exe)
        configs = app.configurations()
        scenarios = app.scenarios(self.policy)
        cs = [(config, scenario) for config in configs for scenario in scenarios]
        for (config, scenario) in tqdm(cs):
            if getattr(scenario, "skip", lambda c: False)(config):
                continue
            scenario.initialize(config)
            # Warm up (clock ramp + cache fill); results discarded.  erase_tweet
            # mutates the DB and restarts the server on continue_(), so skip its
            # warm-up to avoid exhausting tweets / thrashing restarts.
            for _ in range(self.WARMUP_ITERS):
                scenario.run()
                scenario.continue_()
            for _ in range(N):
                result = scenario.run()
                if isinstance(result, dict) and all(key in result for key in ['sc', 'u', 'n', 't']):
                    data.append(result)
                else:
                    print(f"Invalid result for scenario {scenario.sc} with config {config}: {result}")
                scenario.continue_()
            scenario.finalize()
        app.stop()
        self.reporter = self.Reporter(self.title, data, app.dep_vars(), app.indep_vars())
        if folder is not None:
            self.reporter.save(folder)
        self.N = N

    def load(self, N=DEFAULT_N):
        self.reporter = self.Reporter(self.title, data=os.path.join(self.root_folder))
        self.N = N
            
    def generate(self, baseline=None):
        assert(self.reporter is not None)
        self.reporter.generate(self.root_folder, N=self.N, baseline_folder=baseline)

